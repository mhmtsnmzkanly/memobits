use super::artifacts::{
    include_external_dependency_closures, validate_fixed_dependencies,
    write_build_artifact_set_atomically,
};
use super::compiler::{backend_options, build_exports, compile_with_locations, package_interface};
use super::diagnostics::{print_warnings, project_error, source_error};
use super::errors::{CliError, CliResult};
use memobits_project::{
    ExternalSourceArtifact, PackageCompilation, PackageDependency, PackageGraph, PackageNode,
    Project,
};
use memobits_resolve::Target;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

static NEXT_WORKSPACE: AtomicU64 = AtomicU64::new(0);

/// Keeps isolated dependency sidecars alive while compilation and publication
/// use the artifact paths in this graph.
pub(super) struct PreparedGraph {
    graph: PackageGraph,
    _workspace: Option<Workspace>,
}

impl PreparedGraph {
    /// Inspection commands pass None. Builds and runs validate any lock file
    /// against the full source graph before compiling isolated dependencies.
    pub(super) fn load(root: Project, locked: Option<bool>) -> CliResult<Self> {
        Self::load_cached(root, locked, None)
    }

    pub(super) fn load_cached(
        root: Project,
        locked: Option<bool>,
        exports: Option<&mut memobits_project::ExportCache>,
    ) -> CliResult<Self> {
        let declared = match locked {
            Some(required) => super::lockfile::load_source(root, required, exports)?,
            None => PackageGraph::declared(root).map_err(project_error)?,
        };
        Self::prepare(declared, &BTreeMap::new())
    }

    pub(super) fn for_editor(
        declared: PackageGraph,
        overrides: &BTreeMap<PathBuf, String>,
    ) -> CliResult<Self> {
        Self::prepare(declared, overrides)
    }

    fn prepare(
        declared: PackageGraph,
        source_overrides: &BTreeMap<PathBuf, String>,
    ) -> CliResult<Self> {
        let mut builds = ExternalSourceBuilds {
            workspace: None,
            artifacts: BTreeMap::new(),
            source_overrides,
            visited: BTreeSet::new(),
            next_artifact: 0,
        };
        // Every source edge still needs its inherited memory policy checked.
        builds.visit_project(&declared.root, None)?;
        let ExternalSourceBuilds {
            workspace,
            artifacts,
            ..
        } = builds;
        let graph = if artifacts.is_empty() {
            declared
        } else {
            // Only isolated source edges change from declarations to binary
            // imports. Revalidate their interfaces against the original root.
            PackageGraph::load_with_source_overrides_and_external_artifacts(
                declared.root.project.as_ref().clone(),
                source_overrides.clone(),
                artifacts,
            )
            .map_err(project_error)?
        };
        Ok(Self {
            graph,
            _workspace: workspace,
        })
    }

    pub(super) fn compilation(&self) -> PackageCompilation {
        self.graph.compilation()
    }
}

struct Workspace(PathBuf);

impl Workspace {
    fn create() -> CliResult<Self> {
        let parent = std::env::temp_dir();
        fs::create_dir_all(&parent).map_err(|error| CliError::file(parent.display(), error))?;
        loop {
            let sequence = NEXT_WORKSPACE.fetch_add(1, Ordering::Relaxed);
            let path = parent.join(format!(
                "memobits-external-source-{}-{sequence}",
                std::process::id()
            ));
            match fs::create_dir(&path) {
                Ok(()) => return Ok(Self(path)),
                Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(error) => return Err(CliError::file(path.display(), error)),
            }
        }
    }
}

struct ExternalSourceBuilds<'a> {
    workspace: Option<Workspace>,
    artifacts: BTreeMap<PathBuf, ExternalSourceArtifact>,
    source_overrides: &'a BTreeMap<PathBuf, String>,
    visited: BTreeSet<&'a Path>,
    next_artifact: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum MemoryPolicy {
    Growable,
    Fixed(u32),
    FixedAuto,
}

impl MemoryPolicy {
    fn is_fixed(self) -> bool {
        !matches!(self, Self::Growable)
    }
}

impl<'a> ExternalSourceBuilds<'a> {
    fn visit_project(
        &mut self,
        node: &'a PackageNode,
        inherited_policy: Option<MemoryPolicy>,
    ) -> CliResult<()> {
        let policy = memory_policy_for_project(&node.project, inherited_policy)?;
        // Check each incoming edge's policy even when a different alias
        // has already prepared this package's children.
        if !self.visited.insert(&node.project.manifest_path) {
            return Ok(());
        }
        for (alias, dependency) in &node.dependencies {
            let PackageDependency::Source { package, .. } = dependency else {
                continue;
            };
            self.visit_project(package, Some(policy))?;
            let child = &package.project;
            if node.project.manifest.dependencies[alias].isolated()
                && !self.artifacts.contains_key(&child.manifest_path)
            {
                let built = self.build_package(child.as_ref().clone(), alias, Some(policy))?;
                self.artifacts.insert(child.manifest_path.clone(), built);
            }
        }
        Ok(())
    }

    fn build_package(
        &mut self,
        mut project: Project,
        dependency_alias: &str,
        inherited_policy: Option<MemoryPolicy>,
    ) -> CliResult<ExternalSourceArtifact> {
        let policy = memory_policy_for_project(&project, inherited_policy)?;
        match policy {
            MemoryPolicy::Growable => {
                project.manifest.build.alloc = Some(true);
                project.manifest.build.fixed_heap_pages = None;
            }
            MemoryPolicy::Fixed(pages) => {
                project.manifest.build.alloc = Some(false);
                project.manifest.build.fixed_heap_pages = Some(pages);
            }
            MemoryPolicy::FixedAuto => {
                project.manifest.build.alloc = Some(false);
            }
        }
        let graph = PackageGraph::load_with_source_overrides_and_external_artifacts(
            project,
            self.source_overrides.clone(),
            self.artifacts.clone(),
        )
        .map_err(project_error)?;
        let mut compilation = graph.compilation();
        include_external_dependency_closures(&mut compilation.binary_artifacts)?;
        validate_fixed_dependencies(policy.is_fixed(), &compilation.binary_artifacts)?;
        let project = &compilation.project;
        let resolution = memobits_compiler::Request {
            compilation: &compilation,
            target: Target::Library,
            sources: self.source_overrides,
        }
        .resolve();
        print_warnings(&resolution.warnings, &resolution);
        if !resolution.diagnostics.is_empty() {
            return Err(source_error(resolution.diagnostics.clone(), &resolution));
        }
        let program = memobits_compiler::lower(project, &resolution)
            .map_err(|diagnostics| source_error(diagnostics, &resolution))?;
        let exports = build_exports(project, &resolution, &program, true)?;
        let options = backend_options(project, &program, &exports)?;
        let mut bytes =
            compile_with_locations(&program, &exports, &options, &resolution, true, false, &[])?;
        if project
            .manifest
            .host
            .as_ref()
            .is_some_and(|target| target.strip)
        {
            bytes =
                memobits_runtime::without_custom_section(&bytes, memobits_runtime::TRAP_SECTION);
        }
        for dependency in compilation
            .binary_artifacts
            .iter()
            .filter(|dependency| !dependency.external)
        {
            bytes = memobits_package_abi::append_bundled_dependency(
                &bytes,
                &dependency.wasm_module,
                &dependency.selected_exports,
                &dependency.bytes,
            )
            .map_err(|error| CliError::export(error.to_string()))?;
        }
        let interface = package_interface(project, &program, &exports)?.ok_or_else(|| {
            CliError::export(format!(
                "isolated source dependency '{dependency_alias}' uses an unsupported package ABI"
            ))
        })?;
        bytes = interface
            .append_to_wasm(&bytes)
            .map_err(|error| CliError::export(error.to_string()))?;
        interface
            .validate_wasm(&bytes)
            .map_err(|error| CliError::export(error.to_string()))?;

        bytes = super::publication::describe(
            project,
            memobits_package_abi::artifact::Kind::Library,
            &bytes,
            &compilation.binary_artifacts,
        )?;
        let workspace = match &mut self.workspace {
            Some(workspace) => workspace,
            slot @ None => slot.insert(Workspace::create()?),
        };
        let artifact_path = workspace
            .0
            .join(format!("source-package-{:04}.wasm", self.next_artifact));
        self.next_artifact += 1;
        let external = compilation
            .binary_artifacts
            .into_iter()
            .filter(|dependency| dependency.external)
            .collect::<Vec<_>>();
        write_build_artifact_set_atomically(&artifact_path, &bytes, &external)?;
        Ok(ExternalSourceArtifact {
            artifact_path,
            bytes,
        })
    }
}

fn memory_policy_for_project(
    project: &Project,
    inherited_policy: Option<MemoryPolicy>,
) -> CliResult<MemoryPolicy> {
    if let Some(policy) = inherited_policy {
        let parent_alloc = matches!(policy, MemoryPolicy::Growable);
        if project
            .manifest
            .build
            .alloc
            .is_some_and(|child_alloc| child_alloc != parent_alloc)
        {
            return Err(CliError::export(format!(
                "source package '{}' has an allocator setting that conflicts with its parent's memory policy",
                project.manifest.package.name
            )));
        }
        if let MemoryPolicy::Fixed(pages) = policy {
            if project
                .manifest
                .build
                .fixed_heap_pages
                .is_some_and(|configured| configured != pages)
            {
                return Err(CliError::export(format!(
                    "source package '{}' configures a different fixed_heap_pages value than its fixed-memory parent",
                    project.manifest.package.name
                )));
            }
        }
        return Ok(policy);
    }
    Ok(if project.manifest.alloc() {
        MemoryPolicy::Growable
    } else if let Some(pages) = project.manifest.build.fixed_heap_pages {
        MemoryPolicy::Fixed(pages)
    } else {
        MemoryPolicy::FixedAuto
    })
}

impl Drop for Workspace {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}
