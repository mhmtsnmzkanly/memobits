use crate::abi_bridge::{
    append_binary_artifacts, append_binary_exports, append_binary_type_exports, append_enum_source,
    append_record_source, package_abi_contains_list, package_abi_type_name,
};
use crate::discover::{load_source_project, Module, Project};
use crate::export_cache::{ExportCache, ExportLoad, Visibility};
use crate::manifest::{invalid, io, DependencyKind, Error};
use std::{collections::BTreeMap, fs, path::PathBuf, sync::Arc};

#[derive(Debug)]
pub struct PackageGraph {
    pub root: Arc<PackageNode>,
}

#[derive(Clone, Debug)]
pub struct ExternalSourceArtifact {
    pub artifact_path: PathBuf,
    pub bytes: Vec<u8>,
}

/// Source module address in the root compilation namespace, paired with its
/// declaring package identity.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SourcePackageModule {
    pub name: String,
    /// Dependency alias path that owns this module; empty for the root.
    pub namespace: String,
    pub path: PathBuf,
    pub package: PackageIdentity,
}

/// One explicitly selected source export exposed through a dependency alias.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SourcePackageExport {
    pub dependency_alias: String,
    pub export_alias: String,
    /// Fully-qualified path in the root compilation namespace.
    pub path: String,
    pub package: PackageIdentity,
}

/// One selected function export from a validated local binary package.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BinaryPackageExport {
    pub dependency_alias: String,
    pub export_alias: String,
    /// Fully-qualified target path in the root compilation namespace.
    pub path: String,
    pub package: PackageIdentity,
    pub wasm_module: String,
    pub signature: memobits_package_abi::FunctionSignature,
    pub types: Vec<memobits_package_abi::PackageType>,
    pub enums: Vec<memobits_package_abi::PackageEnum>,
}

/// One selected nominal type export from a validated local binary package.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BinaryPackageTypeExport {
    pub dependency_alias: String,
    pub export_alias: String,
    pub path: String,
    pub package: PackageIdentity,
    pub wasm_module: String,
    pub record: Option<memobits_package_abi::PackageType>,
    pub enumeration: Option<memobits_package_abi::PackageEnum>,
    pub types: Vec<memobits_package_abi::PackageType>,
    pub enums: Vec<memobits_package_abi::PackageEnum>,
}

#[derive(Hash, Clone, Debug, PartialEq, Eq)]
pub struct BinaryPackageArtifact {
    pub dependency_alias: String,
    pub aliases: Vec<String>,
    pub wasm_module: String,
    pub selected_exports: Vec<String>,
    pub external: bool,
    pub bytes: Vec<u8>,
    /// Original artifact path, when loaded from the package graph rather than
    /// from an embedded dependency section.
    pub artifact_path: Option<PathBuf>,
}

#[derive(Debug)]
pub struct PackageNode {
    pub project: Arc<Project>,
    pub dependencies: BTreeMap<String, PackageDependency>,
}

#[derive(Debug)]
pub enum PackageDependency {
    Source {
        package: Arc<PackageNode>,
        /// Empty selects every manifest export of the dependency.
        imports: Vec<String>,
        external: bool,
    },
    Binary {
        path: PathBuf,
        bytes: Vec<u8>,
        imports: Vec<String>,
        external: bool,
        interface: memobits_package_abi::PackageInterface,
    },
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct PackageIdentity {
    pub name: String,
    pub version: Option<String>,
}

/// Combined source view consumed by resolution and lowering. Dependency
/// modules are namespaced by their aliases while retaining package identity.
#[derive(Debug)]
pub struct PackageCompilation {
    pub project: Project,
    pub exports: BTreeMap<String, String>,
    pub binary_exports: Vec<BinaryPackageExport>,
    pub binary_type_exports: Vec<BinaryPackageTypeExport>,
    pub binary_artifacts: Vec<BinaryPackageArtifact>,
    /// Synthetic source modules that give selected binary functions a normal
    /// resolver and type-checker surface.
    pub binary_module_sources: BTreeMap<String, String>,
    pub package_for_module: BTreeMap<String, String>,
    /// Manifest directories for file-backed modules, used to confine resource reads.
    pub resource_roots: BTreeMap<String, PathBuf>,
    pub namespace_for_module: BTreeMap<String, String>,
    /// Alternate paths to the same source or binary package.
    pub namespace_aliases: BTreeMap<String, String>,
    pub package_namespaces: std::collections::BTreeSet<String>,
    pub preludes: BTreeMap<String, BTreeMap<String, String>>,
}

impl PackageGraph {
    /// Load every declared local dependency and reject source cycles before
    /// resolution or compilation begins.
    pub fn load(root: Project) -> Result<Self, Error> {
        Self::load_with_source_overrides(root, BTreeMap::new())
    }

    /// Load a graph with locally compiled artifacts for source dependencies
    /// using isolated memory. The map is keyed by each dependency manifest's
    /// canonical path.
    pub fn load_with_external_source_artifacts(
        root: Project,
        artifacts: BTreeMap<PathBuf, ExternalSourceArtifact>,
    ) -> Result<Self, Error> {
        Self::load_with_source_overrides_and_external_artifacts(root, BTreeMap::new(), artifacts)
    }

    /// Load a project graph using in-memory source text for matching canonical
    /// module paths. This supports editor analysis without writing buffers to
    /// disk; manifests and binary artifacts are still read from their paths.
    pub fn load_with_source_overrides(
        root: Project,
        source_overrides: BTreeMap<PathBuf, String>,
    ) -> Result<Self, Error> {
        Self::load_internal(root, source_overrides, BTreeMap::new(), true, None)
    }

    /// Load source overrides and prebuilt artifacts for isolated
    /// source dependencies in one graph.
    pub fn load_with_source_overrides_and_external_artifacts(
        root: Project,
        source_overrides: BTreeMap<PathBuf, String>,
        external_source_artifacts: BTreeMap<PathBuf, ExternalSourceArtifact>,
    ) -> Result<Self, Error> {
        Self::load_internal(
            root,
            source_overrides,
            external_source_artifacts,
            true,
            None,
        )
    }

    /// Inspect the declared source graph before external packages are built.
    /// Preserve source identities and transitive edges for lock files and deps.
    pub fn declared(root: Project) -> Result<Self, Error> {
        Self::declared_with_overrides(root, BTreeMap::new())
    }

    /// Keep source edges visible while checking unsaved dependency exports.
    pub fn declared_with_overrides(
        root: Project,
        overrides: BTreeMap<PathBuf, String>,
    ) -> Result<Self, Error> {
        Self::load_internal(root, overrides, BTreeMap::new(), false, None)
    }

    /// As in `declared_with_overrides`, read the current text for every selected
    /// module. Reuse visibility only for identical contents. Replace the cache
    /// on success so unselected modules expire and failed loads cannot publish
    /// a partial generation.
    pub fn declared_cached(
        root: Project,
        overrides: BTreeMap<PathBuf, String>,
        cache: &mut ExportCache,
    ) -> Result<Self, Error> {
        let mut next = ExportCache::default();
        let graph = Self::load_internal(
            root,
            overrides,
            BTreeMap::new(),
            false,
            Some(ExportLoad::new(cache, &mut next)),
        )?;
        *cache = next;
        Ok(graph)
    }

    fn load_internal(
        root: Project,
        source_overrides: BTreeMap<PathBuf, String>,
        external_source_artifacts: BTreeMap<PathBuf, ExternalSourceArtifact>,
        require_external_source_artifacts: bool,
        export_cache: Option<ExportLoad<'_>>,
    ) -> Result<Self, Error> {
        let root = Arc::new(root);
        let mut loader = GraphLoader {
            active: Vec::new(),
            loaded: BTreeMap::new(),
            identities: BTreeMap::new(),
            selections: BTreeMap::new(),
            source_placement: BTreeMap::new(),
            source_overrides,
            export_visibility: BTreeMap::new(),
            export_cache,
            external_source_artifacts,
            require_external_source_artifacts,
        };
        let root_name = root.manifest.package.name.clone();
        let root = loader.load_source(root, root_name)?;
        Ok(Self { root })
    }

    /// Enumerate root and transitive source modules under their dependency
    /// aliases. Paths remain the canonical source files from each package.
    pub fn source_modules(&self) -> Vec<SourcePackageModule> {
        let mut modules = Vec::new();
        append_source_modules(&self.root, "", &mut modules);
        modules.sort_by(|left, right| left.name.cmp(&right.name));
        modules
    }

    /// Resolve the selected export names of a direct source dependency into
    /// the qualified module namespace used by the root compiler.
    pub fn source_exports(&self) -> Vec<SourcePackageExport> {
        let mut exports = Vec::new();
        append_source_exports(&self.root, "", &mut exports);
        exports.retain(|export| !export.dependency_alias.is_empty());
        exports.sort_by(|left, right| {
            (&left.dependency_alias, &left.export_alias)
                .cmp(&(&right.dependency_alias, &right.export_alias))
        });
        exports
    }

    /// Build the root project view used by the resolver. All source nodes are
    /// visible under deterministic alias-qualified module names.
    pub fn compilation(&self) -> PackageCompilation {
        let mut modules = self.source_modules();
        let mut exports = BTreeMap::new();
        append_export_map(&self.root, "", &mut exports);

        // A diamond or repeated alias can reach one source package twice.
        // Keep every alias's selected exports, but lower each definition once.
        let mut owners = BTreeMap::new();
        let mut namespace_aliases = BTreeMap::new();
        modules.retain(|module| {
            let Some(node) = package_at_namespace(&self.root, &module.namespace) else {
                return true;
            };
            let owner = owners
                .entry(&node.project.manifest_path)
                .or_insert_with(|| module.namespace.clone());
            if *owner == module.namespace {
                return true;
            }
            namespace_aliases.insert(module.namespace.clone(), owner.clone());
            false
        });
        for (alias, target) in &mut exports {
            if let Some((namespace, _)) = alias.rsplit_once("::") {
                if let Some(owner) = namespace_aliases.get(namespace) {
                    target.replace_range(..namespace.len(), owner);
                }
            }
        }
        let mut binary_exports = Vec::new();
        append_binary_exports(&self.root, "", &mut binary_exports);
        binary_exports.sort_by(|left, right| left.path.cmp(&right.path));
        let mut binary_type_exports = Vec::new();
        append_binary_type_exports(&self.root, "", &mut binary_type_exports);
        binary_type_exports.sort_by(|left, right| left.path.cmp(&right.path));
        let mut binary_artifacts = Vec::new();
        append_binary_artifacts(&self.root, "", &mut binary_artifacts);
        binary_artifacts.sort_by(|left, right| left.wasm_module.cmp(&right.wasm_module));
        let mut unique_artifacts: Vec<BinaryPackageArtifact> = Vec::new();
        for mut artifact in binary_artifacts {
            if let Some(existing) = unique_artifacts
                .iter_mut()
                .find(|existing| existing.wasm_module == artifact.wasm_module)
            {
                existing.aliases.append(&mut artifact.aliases);
                existing.aliases.sort();
                existing.aliases.dedup();
            } else {
                artifact.aliases.sort();
                artifact.aliases.dedup();
                unique_artifacts.push(artifact);
            }
        }
        let binary_artifacts = unique_artifacts;
        // Synthetic ABI modules also need one nominal and function identity.
        let mut binary_owners = BTreeMap::new();
        for (wasm_module, namespace, alias, path) in binary_exports
            .iter()
            .map(|e| {
                (
                    &e.wasm_module,
                    &e.dependency_alias,
                    &e.export_alias,
                    &e.path,
                )
            })
            .chain(binary_type_exports.iter().map(|e| {
                (
                    &e.wasm_module,
                    &e.dependency_alias,
                    &e.export_alias,
                    &e.path,
                )
            }))
        {
            let owner = binary_owners
                .entry(wasm_module.clone())
                .or_insert_with(|| namespace.clone());
            if owner != namespace {
                namespace_aliases.insert(namespace.clone(), owner.clone());
                exports.insert(
                    format!("{namespace}::{alias}"),
                    format!("{owner}{}", &path[namespace.len()..]),
                );
            }
        }
        binary_exports.retain(|export| !namespace_aliases.contains_key(&export.dependency_alias));
        binary_type_exports
            .retain(|export| !namespace_aliases.contains_key(&export.dependency_alias));
        let mut binary_module_sources = BTreeMap::<String, String>::new();
        let mut declared_binary_functions = std::collections::BTreeSet::new();
        let mut declared_binary_types = std::collections::BTreeSet::new();
        for export in &binary_type_exports {
            exports.insert(
                format!("{}::{}", export.dependency_alias, export.export_alias),
                export.path.clone(),
            );
            if let Some(record) = &export.record {
                append_record_source(
                    &mut binary_module_sources,
                    &mut declared_binary_types,
                    &export.dependency_alias,
                    record,
                    &export.types,
                );
            }
            if let Some(enumeration) = &export.enumeration {
                append_enum_source(
                    &mut binary_module_sources,
                    &mut declared_binary_types,
                    &export.dependency_alias,
                    enumeration,
                    &export.enums,
                );
            }
        }
        for export in &binary_exports {
            let Some((module, name)) = export.path.rsplit_once("::") else {
                continue;
            };
            exports.insert(
                format!("{}::{}", export.dependency_alias, export.export_alias),
                export.path.clone(),
            );
            if !declared_binary_functions.insert(export.path.clone()) {
                continue;
            }
            for record in &export.types {
                append_record_source(
                    &mut binary_module_sources,
                    &mut declared_binary_types,
                    &export.dependency_alias,
                    record,
                    &export.types,
                );
            }
            for enumeration in &export.enums {
                append_enum_source(
                    &mut binary_module_sources,
                    &mut declared_binary_types,
                    &export.dependency_alias,
                    enumeration,
                    &export.enums,
                );
            }
            let source = binary_module_sources.entry(module.to_owned()).or_default();
            if (export
                .signature
                .parameters
                .iter()
                .any(|parameter| package_abi_contains_list(&parameter.ty))
                || export
                    .signature
                    .result
                    .as_ref()
                    .is_some_and(package_abi_contains_list))
                && !source.contains("use alloc::List;")
            {
                source.push_str("use alloc::List;\n");
            }
            source.push_str(&format!(
                "pub extern fn {name}({}){};\n",
                export
                    .signature
                    .parameters
                    .iter()
                    .enumerate()
                    .map(|(index, parameter)| {
                        let access = match parameter.access {
                            memobits_package_abi::ParameterAccess::Owned => "",
                            memobits_package_abi::ParameterAccess::Borrow => "borrow ",
                            memobits_package_abi::ParameterAccess::Share => "share ",
                        };
                        format!(
                            "arg{index}: {access}{}",
                            package_abi_type_name(&parameter.ty, &export.dependency_alias)
                        )
                    })
                    .collect::<Vec<_>>()
                    .join(", "),
                export
                    .signature
                    .result
                    .as_ref()
                    .map(|result| {
                        let source = result
                            .borrowed_string_option()
                            .map(|(source_parameter, _)| source_parameter)
                            .or_else(|| {
                                result
                                    .borrowed_string_array()
                                    .map(|(source_parameter, _, _)| source_parameter)
                            })
                            .or_else(|| {
                                result
                                    .borrowed_string_record()
                                    .map(|(source_parameter, _, _, _, _)| source_parameter)
                            })
                            .or_else(|| {
                                result
                                    .borrowed_string_enum()
                                    .map(|(source_parameter, _, _, _, _, _)| source_parameter)
                            })
                            .map(|source_parameter| format!(" from arg{source_parameter}"))
                            .unwrap_or_default();
                        format!(
                            " -> {}{source}",
                            package_abi_type_name(result, &export.dependency_alias)
                        )
                    })
                    .unwrap_or_default(),
            ));
        }
        let mut resource_roots = BTreeMap::new();
        let mut package_for_module = BTreeMap::new();
        let mut namespace_for_module = BTreeMap::new();
        let mut preludes = BTreeMap::new();
        for module in &modules {
            package_for_module.insert(module.name.clone(), package_key(&module.package));
            namespace_for_module.insert(module.name.clone(), module.namespace.clone());
            if let Some(node) = package_at_namespace(&self.root, &module.namespace) {
                if let Some(root) = node.project.manifest_path.parent() {
                    resource_roots.insert(module.name.clone(), root.to_owned());
                }
                preludes.insert(
                    module.name.clone(),
                    node.project
                        .manifest
                        .prelude
                        .iter()
                        .map(|(alias, path)| {
                            let path = qualify_package_path(&module.namespace, path, &exports);
                            (alias.clone(), path)
                        })
                        .collect(),
                );
            }
        }
        for (namespace, package, types) in binary_exports
            .iter()
            .map(|export| (&export.dependency_alias, &export.package, &export.types))
            .chain(
                binary_type_exports
                    .iter()
                    .map(|export| (&export.dependency_alias, &export.package, &export.types)),
            )
        {
            for record in types {
                let module = if record.module.is_empty() {
                    namespace.clone()
                } else {
                    format!("{namespace}::{}", record.module)
                };
                package_for_module.insert(module.clone(), package_key(package));
                namespace_for_module.insert(module.clone(), namespace.clone());
                preludes.entry(module).or_default();
            }
        }
        for export in &binary_exports {
            if let Some((module, _)) = export.path.rsplit_once("::") {
                package_for_module.insert(module.to_owned(), package_key(&export.package));
                namespace_for_module.insert(module.to_owned(), export.dependency_alias.clone());
                preludes.entry(module.to_owned()).or_default();
            }
        }
        for export in &binary_type_exports {
            if let Some((module, _)) = export.path.rsplit_once("::") {
                package_for_module.insert(module.to_owned(), package_key(&export.package));
                namespace_for_module.insert(module.to_owned(), export.dependency_alias.clone());
                preludes.entry(module.to_owned()).or_default();
            }
        }
        let package_namespaces = exports
            .keys()
            .filter_map(|key| {
                key.rsplit_once("::")
                    .map(|(namespace, _)| namespace.to_owned())
            })
            .filter(|namespace| !namespace.is_empty())
            .chain(namespace_aliases.keys().cloned())
            .chain(modules.iter().filter_map(|module| {
                (!module.namespace.is_empty()).then_some(module.namespace.clone())
            }))
            .collect();
        let root = &self.root.project;
        let mut project_modules = modules
            .into_iter()
            .map(|module| Module {
                name: module.name,
                path: module.path,
            })
            .chain(binary_module_sources.keys().map(|name| Module {
                name: name.clone(),
                path: PathBuf::new(),
            }))
            .collect::<Vec<_>>();
        project_modules.sort_by(|left, right| left.name.cmp(&right.name));
        let project = Project {
            manifest_path: root.manifest_path.clone(),
            source_root: root.source_root.clone(),
            manifest: root.manifest.clone(),
            modules: project_modules,
        };
        PackageCompilation {
            project,
            exports,
            binary_exports,
            binary_type_exports,
            binary_artifacts,
            binary_module_sources,
            package_for_module,
            resource_roots,
            namespace_for_module,
            package_namespaces,
            namespace_aliases,
            preludes,
        }
    }
}

fn package_identity(project: &Project) -> PackageIdentity {
    PackageIdentity {
        name: project.manifest.package.name.clone(),
        version: project.manifest.package.version.clone(),
    }
}

fn append_source_modules(
    node: &PackageNode,
    namespace: &str,
    output: &mut Vec<SourcePackageModule>,
) {
    let identity = package_identity(&node.project);
    for module in &node.project.modules {
        output.push(SourcePackageModule {
            name: if namespace.is_empty() {
                module.name.clone()
            } else {
                format!("{namespace}::{}", module.name)
            },
            namespace: namespace.to_owned(),
            path: module.path.clone(),
            package: identity.clone(),
        });
    }
    for (alias, dependency) in &node.dependencies {
        if let PackageDependency::Source { package, .. } = dependency {
            let nested = if namespace.is_empty() {
                alias.clone()
            } else {
                format!("{namespace}::{alias}")
            };
            append_source_modules(package, &nested, output);
        }
    }
}

fn append_source_exports(
    node: &PackageNode,
    namespace: &str,
    output: &mut Vec<SourcePackageExport>,
) {
    for (alias, dependency) in &node.dependencies {
        if let PackageDependency::Source {
            package, imports, ..
        } = dependency
        {
            let child_namespace = if namespace.is_empty() {
                alias.clone()
            } else {
                format!("{namespace}::{alias}")
            };
            let identity = package_identity(&package.project);
            for (export_alias, target) in &package.project.manifest.export {
                if imports.is_empty() || imports.iter().any(|selected| selected == target) {
                    output.push(SourcePackageExport {
                        dependency_alias: child_namespace.clone(),
                        export_alias: export_alias.clone(),
                        path: format!("{child_namespace}::{target}"),
                        package: identity.clone(),
                    });
                }
            }
            append_source_exports(package, &child_namespace, output);
        }
    }
}

fn append_export_map(node: &PackageNode, namespace: &str, output: &mut BTreeMap<String, String>) {
    for (alias, dependency) in &node.dependencies {
        if let PackageDependency::Source {
            package, imports, ..
        } = dependency
        {
            let child_namespace = if namespace.is_empty() {
                alias.clone()
            } else {
                format!("{namespace}::{alias}")
            };
            for (export_alias, target) in &package.project.manifest.export {
                if imports.is_empty() || imports.iter().any(|selected| selected == target) {
                    output.insert(
                        format!("{child_namespace}::{export_alias}"),
                        format!("{child_namespace}::{target}"),
                    );
                }
            }
            append_export_map(package, &child_namespace, output);
        }
    }
}

fn package_at_namespace<'a>(node: &'a PackageNode, namespace: &str) -> Option<&'a PackageNode> {
    if namespace.is_empty() {
        return Some(node);
    }
    let (alias, rest) = namespace.split_once("::").unwrap_or((namespace, ""));
    match node.dependencies.get(alias)? {
        PackageDependency::Source { package, .. } => {
            if rest.is_empty() {
                Some(package)
            } else {
                package_at_namespace(package, rest)
            }
        }
        PackageDependency::Binary { .. } => None,
    }
}

pub(crate) fn package_key(identity: &PackageIdentity) -> String {
    match &identity.version {
        Some(version) => format!("{}@{version}", identity.name),
        None => identity.name.clone(),
    }
}

pub(crate) fn qualify_package_path(
    namespace: &str,
    path: &str,
    exports: &BTreeMap<String, String>,
) -> String {
    let base = if namespace.is_empty() || path.starts_with(&format!("{namespace}::")) {
        path.to_owned()
    } else {
        format!("{namespace}::{path}")
    };
    exports
        .iter()
        .filter(|(alias, _)| base == alias.as_str() || base.starts_with(&format!("{alias}::")))
        .max_by_key(|(alias, _)| alias.len())
        .map(|(alias, target)| format!("{target}{}", base.strip_prefix(alias).unwrap_or_default()))
        .unwrap_or(base)
}

struct GraphLoader<'a> {
    active: Vec<(PathBuf, String)>,
    loaded: BTreeMap<PathBuf, Arc<PackageNode>>,
    identities: BTreeMap<PackageIdentity, PathBuf>,
    source_placement: BTreeMap<PathBuf, (bool, bool)>,
    selections: BTreeMap<PackageIdentity, std::collections::BTreeSet<String>>,
    source_overrides: BTreeMap<PathBuf, String>,
    // Canonical paths identify modules only during this load. Any reuse
    // across loads must check the current text, including editor overrides.
    export_visibility: BTreeMap<PathBuf, Arc<Visibility>>,
    export_cache: Option<ExportLoad<'a>>,
    external_source_artifacts: BTreeMap<PathBuf, ExternalSourceArtifact>,
    require_external_source_artifacts: bool,
}

impl GraphLoader<'_> {
    fn load_source(
        &mut self,
        project: Arc<Project>,
        alias_path: String,
    ) -> Result<Arc<PackageNode>, Error> {
        let manifest_path = project.manifest_path.clone();
        if let Some((_, cycle)) = self.active.iter().find(|(path, _)| path == &manifest_path) {
            return Err(invalid(format!(
                "package dependency cycle: {cycle} -> {alias_path}"
            )));
        }
        if let Some(package) = self.loaded.get(&manifest_path) {
            return Ok(Arc::clone(package));
        }
        let identity = PackageIdentity {
            name: project.manifest.package.name.clone(),
            version: project.manifest.package.version.clone(),
        };
        if let Some(previous) = self.identities.get(&identity) {
            if previous != &manifest_path {
                return Err(invalid(format!(
                    "package identity '{}{}' resolves to multiple manifests",
                    identity.name,
                    identity
                        .version
                        .as_deref()
                        .map(|version| format!("@{version}"))
                        .unwrap_or_default()
                )));
            }
        } else {
            self.identities.insert(identity, manifest_path.clone());
        }
        self.active
            .push((manifest_path.clone(), alias_path.clone()));
        let mut dependencies = BTreeMap::new();
        let manifest_dir = manifest_path
            .parent()
            .expect("canonical manifest has a parent");
        for (alias, dependency) in &project.manifest.dependencies {
            let dependency_path = manifest_dir.join(&dependency.src);
            let imports = dependency.import.clone();
            let loaded = match dependency.kind {
                DependencyKind::Source => {
                    let dependency_project =
                        load_source_project(&dependency_path, project.manifest.host_name())?;
                    let identity = PackageIdentity {
                        name: dependency_project.manifest.package.name.clone(),
                        version: dependency_project.manifest.package.version.clone(),
                    };
                    if self
                        .source_placement
                        .insert(
                            dependency_project.manifest_path.clone(),
                            (dependency.external, dependency.isolated()),
                        )
                        .is_some_and(|previous| {
                            previous != (dependency.external, dependency.isolated())
                        })
                    {
                        return Err(invalid(format!(
                            "source aliases for package '{}' mix inline and external placement or memory models",
                            identity.name
                        )));
                    }
                    let exports = &dependency_project.manifest.export;
                    let selection: std::collections::BTreeSet<String> = if imports.is_empty() {
                        exports.values().cloned().collect()
                    } else {
                        imports.iter().cloned().collect()
                    };
                    // An implicit selection already consists of manifest targets.
                    let targets = (!imports.is_empty()).then(|| {
                        exports
                            .values()
                            .map(String::as_str)
                            .collect::<std::collections::BTreeSet<_>>()
                    });
                    // Speculate only on implicit (already selected) targets.
                    // Errors are consumed in the original selection order below.
                    let mut pending = if imports.is_empty() {
                        self.plan_exports(&dependency_project, &selection)
                    } else {
                        BTreeMap::new()
                    };
                    for selected in &selection {
                        if targets
                            .as_ref()
                            .is_some_and(|all| !all.contains(selected.as_str()))
                        {
                            return Err(invalid(format!(
                                "dependency '{alias}' selects missing export '{selected}'"
                            )));
                        }
                        if let Err(reason) =
                            self.validate_public_export(&dependency_project, selected, &mut pending)
                        {
                            return Err(invalid(format!(
                                "dependency '{alias}' cannot import export '{selected}': {reason}"
                            )));
                        }
                    }
                    if self
                        .selections
                        .get(&identity)
                        .is_some_and(|existing| existing != &selection)
                    {
                        return Err(invalid(format!(
                            "dependency aliases for package '{}' select different exports",
                            identity.name
                        )));
                    }
                    if dependency.isolated()
                        && self.require_external_source_artifacts
                        && !self
                            .external_source_artifacts
                            .contains_key(&dependency_project.manifest_path)
                    {
                        return Err(invalid(format!(
                            "isolated source dependency '{alias}' has not been compiled to a package artifact"
                        )));
                    }
                    if dependency.isolated()
                        && self
                            .external_source_artifacts
                            .contains_key(&dependency_project.manifest_path)
                    {
                        let artifact =
                            &self.external_source_artifacts[&dependency_project.manifest_path];
                        let interface = memobits_package_abi::PackageInterface::from_wasm(&artifact.bytes)
                            .map_err(|error| invalid(format!(
                                "isolated source dependency '{alias}' has invalid package interface metadata: {error}"
                            )))?;
                        interface.validate_wasm(&artifact.bytes).map_err(|error| invalid(format!(
                            "isolated source dependency '{alias}' does not match its package interface: {error}"
                        )))?;
                        if interface.package.name != identity.name
                            || interface.package.version != identity.version
                        {
                            return Err(invalid(format!(
                                "isolated source dependency '{alias}' artifact identity does not match its source manifest"
                            )));
                        }
                        for selected in &selection {
                            if !interface
                                .exports
                                .iter()
                                .any(|export| export.target == *selected)
                                && !interface
                                    .type_exports
                                    .iter()
                                    .any(|export| export.target == *selected)
                            {
                                return Err(invalid(format!(
                                    "isolated source dependency '{alias}' artifact is missing selected export '{selected}'"
                                )));
                            }
                        }
                        if let Some(previous) = self.identities.get(&identity) {
                            if previous != &dependency_project.manifest_path {
                                return Err(invalid(format!(
                                    "package identity '{}' resolves to multiple manifests",
                                    identity.name
                                )));
                            }
                        } else {
                            self.identities
                                .insert(identity.clone(), dependency_project.manifest_path.clone());
                        }
                        if self
                            .selections
                            .get(&identity)
                            .is_some_and(|existing| existing != &selection)
                        {
                            return Err(invalid(format!(
                                "dependency aliases for package '{}' select different exports",
                                identity.name
                            )));
                        }
                        self.selections.insert(identity, selection);
                        PackageDependency::Binary {
                            path: artifact.artifact_path.clone(),
                            bytes: artifact.bytes.clone(),
                            imports,
                            external: dependency.external,
                            interface,
                        }
                    } else {
                        self.selections.insert(identity, selection);
                        PackageDependency::Source {
                            package: self.load_source(
                                Arc::new(dependency_project),
                                format!("{alias_path}::{alias}"),
                            )?,
                            imports,
                            external: dependency.external,
                        }
                    }
                }
                DependencyKind::Binary => {
                    let path = fs::canonicalize(&dependency_path)
                        .map_err(|error| io(&dependency_path, error))?;
                    if !path.is_file() {
                        return Err(invalid(format!(
                            "binary dependency is not a file: {}",
                            path.display()
                        )));
                    }
                    let bytes = fs::read(&path).map_err(|error| io(&path, error))?;
                    let interface = memobits_package_abi::PackageInterface::from_wasm(&bytes)
                        .map_err(|error| {
                            invalid(format!(
                                "binary dependency '{alias}' has invalid package interface metadata: {error}"
                            ))
                        })?;
                    memobits_package_abi::bundled_dependencies(&bytes).map_err(|error| {
                        invalid(format!(
                            "binary dependency '{alias}' has invalid embedded dependencies: {error}"
                        ))
                    })?;
                    interface.validate_wasm(&bytes).map_err(|error| {
                        invalid(format!(
                            "binary dependency '{alias}' does not match its package interface: {error}"
                        ))
                    })?;
                    let identity = PackageIdentity {
                        name: interface.package.name.clone(),
                        version: interface.package.version.clone(),
                    };
                    if let Some(previous) = self.identities.get(&identity) {
                        if previous != &path {
                            return Err(invalid(format!(
                                "package identity '{}{}' resolves to multiple artifacts",
                                identity.name,
                                identity
                                    .version
                                    .as_deref()
                                    .map(|version| format!("@{version}"))
                                    .unwrap_or_default()
                            )));
                        }
                    } else {
                        self.identities.insert(identity.clone(), path.clone());
                    }
                    let selection: std::collections::BTreeSet<String> = if imports.is_empty() {
                        interface
                            .exports
                            .iter()
                            .map(|export| export.target.clone())
                            .chain(
                                interface
                                    .type_exports
                                    .iter()
                                    .map(|export| export.target.clone()),
                            )
                            .collect()
                    } else {
                        imports.iter().cloned().collect()
                    };
                    for selected in &selection {
                        if !interface
                            .exports
                            .iter()
                            .any(|export| export.target == *selected)
                            && !interface
                                .type_exports
                                .iter()
                                .any(|export| export.target == *selected)
                        {
                            return Err(invalid(format!(
                                "binary dependency '{alias}' selects missing export '{selected}'"
                            )));
                        }
                    }
                    if self
                        .selections
                        .get(&identity)
                        .is_some_and(|existing| existing != &selection)
                    {
                        return Err(invalid(format!(
                            "dependency aliases for package '{}' select different exports",
                            identity.name
                        )));
                    }
                    self.selections.insert(identity, selection);
                    PackageDependency::Binary {
                        path,
                        bytes,
                        imports,
                        external: dependency.external,
                        interface,
                    }
                }
            };
            dependencies.insert(alias.clone(), loaded);
        }
        for target in project.manifest.prelude.values() {
            let Some((alias, name)) = target.split_once("::") else {
                continue;
            };
            let Some(dependency) = dependencies.get(alias) else {
                continue;
            };
            let selected = match dependency {
                PackageDependency::Source {
                    package, imports, ..
                } => package
                    .project
                    .manifest
                    .export
                    .get(name)
                    .is_some_and(|path| imports.is_empty() || imports.contains(path)),
                PackageDependency::Binary {
                    interface, imports, ..
                } => interface
                    .exports
                    .iter()
                    .map(|e| (&e.alias, &e.target))
                    .chain(interface.type_exports.iter().map(|e| (&e.alias, &e.target)))
                    .any(|(item, path)| {
                        item == name && (imports.is_empty() || imports.contains(path))
                    }),
            };
            if !selected {
                return Err(invalid(format!(
                    "prelude target '{target}' is not a selected export"
                )));
            }
        }
        self.active.pop();
        let node = Arc::new(PackageNode {
            project,
            dependencies,
        });
        self.loaded.insert(manifest_path, Arc::clone(&node));
        Ok(node)
    }

    fn plan_exports<'p>(
        &self,
        project: &'p Project,
        selection: &std::collections::BTreeSet<String>,
    ) -> Pending<'p> {
        use std::sync::Mutex;
        static ACTIVE: Mutex<()> = Mutex::new(());
        let mut pending = Pending::new();
        if self.export_cache.is_some() || project.modules.len() < 4 || selection.len() < 4 {
            return pending;
        }
        let Ok(_permit) = ACTIVE.try_lock() else {
            return pending;
        };
        let mut seen = std::collections::BTreeSet::new();
        let mut batch = Vec::new();
        let mut bytes = 0usize;
        for target in selection {
            let Ok((module, _)) = export_target(project, target) else {
                break;
            };
            if self.export_visibility.contains_key(&module.path) || !seen.insert(&module.path) {
                continue;
            }
            // Keep overlays, very large files and non-regular inputs on
            // the ordinary path. Limit speculative input to one batch.
            if self.source_overrides.contains_key(&module.path) {
                break;
            }
            let Ok(meta) = fs::metadata(&module.path) else {
                break;
            };
            if !meta.is_file() || meta.len() > (512 * 1024 - bytes) as u64 {
                break;
            }
            bytes += meta.len() as usize;
            batch.push(module);
            if batch.len() == 32 {
                break;
            }
        }
        if batch.len() < 4 || bytes < 64 * 1024 {
            return pending;
        }
        let available = std::thread::available_parallelism().map_or(1, usize::from);
        let workers = export_workers(batch.len(), bytes, available);
        if workers > 1 {
            pending = parse_batch(&batch, workers);
        }
        pending
    }

    fn validate_public_export(
        &mut self,
        project: &Project,
        target: &str,
        pending: &mut Pending<'_>,
    ) -> Result<(), String> {
        use std::collections::btree_map::Entry;
        let (module, name) = export_target(project, target)?;
        let declarations = match self.export_visibility.entry(module.path.clone()) {
            Entry::Occupied(entry) => entry.into_mut(),
            Entry::Vacant(entry) => {
                let text = self.source_overrides.get(&module.path);
                entry.insert(match pending.remove(&module.path) {
                    Some(parsed) => parsed?,
                    None => export_visibility(
                        module,
                        text.map(String::as_str),
                        self.export_cache.as_mut(),
                    )?,
                })
            }
        };
        match declarations.get(name) {
            Some(true) => Ok(()),
            Some(false) => Err("declaration is private".into()),
            None => Err("target is not a public function, type or interface".into()),
        }
    }
}

#[cfg(test)]
thread_local! {
    pub(super) static EXPORT_PARSES: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

fn export_visibility(
    module: &Module,
    overlay: Option<&str>,
    cache: Option<&mut ExportLoad<'_>>,
) -> Result<Arc<Visibility>, String> {
    let disk;
    let text = if let Some(text) = overlay {
        text
    } else {
        disk = fs::read_to_string(&module.path)
            .map_err(|error| format!("{}: {error}", module.path.display()))?;
        &disk
    };
    match cache {
        Some(cache) => cache.lookup(text, || parse_visibility(module, text)),
        None => parse_visibility(module, text).map(Arc::new),
    }
}

fn parse_visibility(module: &Module, text: &str) -> Result<Visibility, String> {
    use memobits_syntax::ItemKind;
    #[cfg(test)]
    EXPORT_PARSES.set(EXPORT_PARSES.get() + 1);
    let parsed = memobits_syntax::parse(memobits_diagnostics::SourceId(0), text);
    if !parsed.diagnostics.is_empty() {
        return Err(format!("module '{}' has syntax errors", module.name));
    }
    let mut declarations = BTreeMap::new();
    for item in parsed.module.items {
        match item.kind {
            ItemKind::Function { name, public, .. }
            | ItemKind::Type { name, public, .. }
            | ItemKind::Interface { name, public, .. } => {
                // Preserve the first match. Duplicate diagnostics belong to resolution.
                declarations.entry(name).or_insert(public);
            }
            _ => {}
        }
    }
    Ok(declarations)
}

fn export_target<'p, 't>(
    project: &'p Project,
    target: &'t str,
) -> Result<(&'p Module, &'t str), String> {
    let target = target.strip_prefix("self::").unwrap_or(target);
    let Some(module) = project
        .modules
        .iter()
        .filter(|module| {
            target
                .strip_prefix(&module.name)
                .is_some_and(|tail| tail.starts_with("::"))
        })
        .max_by_key(|module| module.name.len())
    else {
        return Err("target is not a module-qualified source definition".into());
    };
    let name = &target[module.name.len() + 2..];
    if name.contains("::") || name.is_empty() {
        return Err("only top-level function, type and interface exports are supported".into());
    }
    Ok((module, name))
}

type Pending<'p> = BTreeMap<&'p PathBuf, Result<Arc<Visibility>, String>>;

fn export_workers(modules: usize, bytes: usize, available: usize) -> usize {
    (bytes / (32 * 1024))
        .min(modules / 2)
        .min(available)
        .clamp(1, 3)
}

fn parse_batch<'p>(batch: &[&'p Module], workers: usize) -> Pending<'p> {
    let next = std::sync::atomic::AtomicUsize::new(0);
    // Workers never mutate the loader or publish diagnostics. Dynamic
    // distribution handles very uneven module sizes.
    let parse = || {
        let mut results = Pending::new();
        while let Some(module) = batch.get(next.fetch_add(1, std::sync::atomic::Ordering::Relaxed))
        {
            results.insert(&module.path, export_visibility(module, None, None));
        }
        results
    };
    std::thread::scope(|scope| {
        let handles = (1..workers)
            .filter_map(|_| {
                // Match the CLI compiler stack for recursive descent. Failed
                // spawns leave all unclaimed work for the caller.
                std::thread::Builder::new()
                    .stack_size(256 << 20)
                    .spawn_scoped(scope, &parse)
                    .ok()
            })
            .collect::<Vec<_>>();
        let mut results = parse();
        for handle in handles {
            results.extend(
                handle
                    .join()
                    .unwrap_or_else(|e| std::panic::resume_unwind(e)),
            );
        }
        results
    })
}

#[test]
fn export_budget_requires_both_bytes_and_independent_modules() {
    assert_eq!(export_workers(32, 65535, 4), 1);
    assert_eq!(export_workers(3, 200000, 4), 1);
    assert_eq!(export_workers(4, 65536, 4), 2);
    assert_eq!(export_workers(32, 200000, 1), 1);
    assert_eq!(export_workers(32, 200000, 8), 3);
}
