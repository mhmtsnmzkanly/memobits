use super::artifacts::{
    include_external_dependency_closures, validate_fixed_dependencies,
    write_build_artifact_set_atomically,
};
use super::compiler::{backend_options, build_exports, compile_with_locations, package_interface};
use super::diagnostics::{print_warnings, project_error, source_error};
use super::errors::{CliError, CliResult};
use memobits_project::{DependencyKind, ExternalSourceArtifact, PackageGraph, Project};
use memobits_resolve::{resolve_packages, Target};
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

static NEXT_WORKSPACE: AtomicU64 = AtomicU64::new(0);

/// Prebuilds every source dependency declared with `external = true` into a
/// package artifact and keeps its sidecars alive for the caller's graph build.
pub(super) struct ExternalSourceBuilds {
    workspace: PathBuf,
    artifacts: BTreeMap<PathBuf, ExternalSourceArtifact>,
    source_overrides: BTreeMap<PathBuf, String>,
    active: Vec<PathBuf>,
    visited: Vec<PathBuf>,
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

impl ExternalSourceBuilds {
    pub(super) fn prepare(root: &Project) -> CliResult<Self> {
        Self::prepare_with_source_overrides(root, BTreeMap::new())
    }

    pub(super) fn prepare_with_source_overrides(
        root: &Project,
        source_overrides: BTreeMap<PathBuf, String>,
    ) -> CliResult<Self> {
        let sequence = NEXT_WORKSPACE.fetch_add(1, Ordering::Relaxed);
        let workspace = std::env::temp_dir().join(format!(
            "memobits-external-source-{}-{sequence}",
            std::process::id()
        ));
        fs::create_dir_all(&workspace)
            .map_err(|error| CliError::file(workspace.display(), error))?;
        let mut builds = Self {
            workspace,
            artifacts: BTreeMap::new(),
            source_overrides,
            active: Vec::new(),
            visited: Vec::new(),
            next_artifact: 0,
        };
        builds.visit_project(root, None)?;
        Ok(builds)
    }

    pub(super) fn artifacts(&self) -> BTreeMap<PathBuf, ExternalSourceArtifact> {
        self.artifacts.clone()
    }

    fn visit_project(
        &mut self,
        project: &Project,
        inherited_policy: Option<MemoryPolicy>,
    ) -> CliResult<()> {
        let policy = memory_policy_for_project(project, inherited_policy)?;
        let manifest = project.manifest_path.clone();
        if self.active.contains(&manifest) {
            return Err(CliError::export(format!(
                "package dependency cycle reaches {}",
                manifest.display()
            )));
        }
        if self.visited.contains(&manifest) {
            return Ok(());
        }
        self.active.push(manifest.clone());
        let directory = manifest.parent().unwrap_or(Path::new("."));
        for (alias, dependency) in &project.manifest.dependencies {
            if dependency.kind != DependencyKind::Source {
                continue;
            }
            let child_path = directory.join(&dependency.src);
            let child = load_source_project(&child_path).map_err(project_error)?;
            self.visit_project(&child, Some(policy))?;
            let child_manifest = child.manifest_path.clone();
            if dependency.external && !self.artifacts.contains_key(&child_manifest) {
                let built = self.build_package(child, alias, Some(policy))?;
                self.artifacts.insert(child_manifest, built);
            }
        }
        self.active.pop();
        self.visited.push(manifest);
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
        let resolution = resolve_packages(&compilation, Target::Library);
        print_warnings(&resolution.warnings, &resolution);
        if !resolution.diagnostics.is_empty() {
            return Err(source_error(resolution.diagnostics.clone(), &resolution));
        }
        let program = memobits_analysis::lower_resolved_for_check(
            project,
            &resolution,
            memobits_ownership::check_ownership,
        )
        .map_err(|diagnostics| source_error(diagnostics, &resolution))?;
        let exports = build_exports(project, &resolution, &program, true)?;
        let options = backend_options(project, &program, &exports)?;
        let mut bytes =
            compile_with_locations(&program, &exports, &options, &resolution, true, false)?;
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
                "external source dependency '{dependency_alias}' uses an unsupported package ABI"
            ))
        })?;
        bytes = interface
            .append_to_wasm(&bytes)
            .map_err(|error| CliError::export(error.to_string()))?;
        interface
            .validate_wasm(&bytes)
            .map_err(|error| CliError::export(error.to_string()))?;

        let artifact_path = self
            .workspace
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
                "source package '{}' has a build.alloc setting that conflicts with its parent's memory policy",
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
                    "source package '{}' configures a different build.fixed_heap_pages value than its fixed-memory parent",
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

impl Drop for ExternalSourceBuilds {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.workspace);
    }
}

fn load_source_project(path: &Path) -> Result<Project, memobits_project::Error> {
    if path.is_dir() {
        return Project::load(path, None);
    }
    let canonical = fs::canonicalize(path).map_err(|error| memobits_project::Error::Io {
        path: path.to_owned(),
        source: error,
    })?;
    let parent = canonical.parent().expect("source manifest has a parent");
    let filename = canonical.file_name().expect("source manifest has a name");
    Project::load(parent, Some(Path::new(filename)))
}
