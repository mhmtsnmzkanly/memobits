//! Project manifests and deterministic source-module discovery.
//!
//! Discovery inventories paths only; it does not read or compile source files.
use serde::Deserialize;
use std::{
    collections::BTreeMap,
    fmt, fs,
    path::{Path, PathBuf},
    sync::Arc,
};

mod lock;
pub use lock::{LockedDependency, LockedIdentity, LockedPackage, Lockfile, LOCK_FORMAT_VERSION};

pub const DEFAULT_MANIFEST: &str = "project.toml";

/// Default `[build].stack_size`: 1 MiB.
pub const DEFAULT_STACK_SIZE: u32 = 1024 * 1024;
/// Smallest accepted `[build].stack_size`: 4 KiB.
pub const MIN_STACK_SIZE: u32 = 4 * 1024;
/// Largest accepted `[build].stack_size`: 256 MiB. Together with the reserved
/// low addresses this stays far below the 4 GiB limit of a 32-bit memory and
/// leaves room for static data and the heap.
pub const MAX_STACK_SIZE: u32 = 256 * 1024 * 1024;
/// `[build].stack_size` must be a multiple of this many bytes.
pub const STACK_SIZE_ALIGNMENT: u32 = 16;

#[derive(Debug, Clone, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct Manifest {
    pub package: Package,
    #[serde(default)]
    pub export: BTreeMap<String, String>,
    #[serde(default)]
    pub prelude: BTreeMap<String, String>,
    #[serde(default)]
    pub dependencies: BTreeMap<String, Dependency>,
    #[serde(default)]
    pub build: Build,
    #[serde(default)]
    pub host: Option<Host>,
}

/// Optional `[host]` table. The CLI profile admits only explicitly typed
/// console imports; every other setting remains rejected by `deny_unknown_fields`.
#[derive(Debug, Clone, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct Host {
    pub profile: Option<String>,
    #[serde(default)]
    pub imports: Vec<HostImport>,
}

/// One typed host function import enabled by the selected profile.
#[derive(Debug, Clone, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct HostImport {
    pub module: String,
    pub name: String,
    pub params: Vec<HostValueType>,
    pub result: HostValueType,
}

#[derive(Debug, Clone, Copy, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "lowercase")]
pub enum HostValueType {
    I32,
    U32,
    I64,
    F32,
    F64,
    String,
    /// An optional `string` (`string?`), written `"string?"` in the manifest.
    #[serde(rename = "string?")]
    OptionString,
    /// A `share array<u8, N>` buffer the host fills; `N` comes from the
    /// guest declaration and is passed to the host as the byte length.
    Bytes,
    Unit,
}

/// Optional `[build]` table.
#[derive(Debug, Clone, Default, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct Build {
    /// Size of the stack in bytes. Kept signed so a negative value reaches
    /// validation with a clear message; see [`Manifest::stack_size`].
    pub stack_size: Option<i64>,
    /// Whether the guest allocator and heap are part of the build (the
    /// `alloc` layer). Omitted means enabled; see [`Manifest::alloc`].
    pub alloc: Option<bool>,
}

#[derive(Debug, Clone, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct Package {
    pub name: String,
    pub version: Option<String>,
    pub entry: Option<String>,
    #[serde(default = "default_src")]
    pub src: PathBuf,
}
fn default_src() -> PathBuf {
    PathBuf::from("./src")
}

#[derive(Debug, Clone, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct Dependency {
    #[serde(rename = "type")]
    pub kind: DependencyKind,
    pub src: String,
    /// An empty list selects every public export; omission is an error.
    pub import: Vec<String>,
    #[serde(default)]
    pub external: bool,
}

/// Source dependencies identify manifest-bearing packages; binary dependencies
/// identify compiled artifacts. Locations remain opaque until dependency loading.
#[derive(Debug, Clone, Copy, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "lowercase")]
pub enum DependencyKind {
    Source,
    Binary,
}

#[derive(Debug)]
pub enum Error {
    Io {
        path: PathBuf,
        source: std::io::Error,
    },
    Toml(toml::de::Error),
    Invalid(String),
    /// A `[build]` setting is out of range or malformed.
    Build(String),
}
impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Io { path, source } => write!(f, "{}: {source}", path.display()),
            Self::Toml(source) => write!(f, "invalid project manifest: {source}"),
            Self::Invalid(message) | Self::Build(message) => f.write_str(message),
        }
    }
}
impl std::error::Error for Error {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::Io { source, .. } => Some(source),
            Self::Toml(source) => Some(source),
            _ => None,
        }
    }
}
fn io(path: &Path, source: std::io::Error) -> Error {
    Error::Io {
        path: path.to_owned(),
        source,
    }
}
fn invalid(message: impl Into<String>) -> Error {
    Error::Invalid(message.into())
}
fn identifier(s: &str) -> bool {
    let mut chars = s.chars();
    matches!(chars.next(), Some(c) if c.is_ascii_alphabetic() || c == '_')
        && chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
}
fn definition(s: &str) -> bool {
    !s.is_empty() && s.split("::").all(identifier)
}
impl Manifest {
    pub fn parse(text: &str) -> Result<Self, Error> {
        let manifest: Self = toml::from_str(text).map_err(Error::Toml)?;
        manifest.validate()?;
        Ok(manifest)
    }
    /// The validated stack size in bytes, or the 1 MiB default.
    pub fn stack_size(&self) -> u32 {
        self.build
            .stack_size
            .and_then(|size| u32::try_from(size).ok())
            .unwrap_or(DEFAULT_STACK_SIZE)
    }
    /// Whether the `alloc` layer is enabled (`[build] alloc`, default `true`).
    pub fn alloc(&self) -> bool {
        self.build.alloc.unwrap_or(true)
    }
    pub fn validate(&self) -> Result<(), Error> {
        if let Some(size) = self.build.stack_size {
            let range = format!("{MIN_STACK_SIZE} to {MAX_STACK_SIZE}");
            if size <= 0 {
                return Err(Error::Build(format!(
                    "build.stack_size must be a positive number of bytes ({range}), got {size}"
                )));
            }
            if size < i64::from(MIN_STACK_SIZE) || size > i64::from(MAX_STACK_SIZE) {
                return Err(Error::Build(format!(
                    "build.stack_size {size} is outside the supported range of {range} bytes"
                )));
            }
            if size % i64::from(STACK_SIZE_ALIGNMENT) != 0 {
                return Err(Error::Build(format!(
                    "build.stack_size {size} must be a multiple of {STACK_SIZE_ALIGNMENT} bytes"
                )));
            }
        }
        if let Some(host) = &self.host {
            match host.profile.as_deref() {
                None => return Err(invalid("host.profile is required; supported profile: cli")),
                Some("cli") => {}
                Some(profile) => {
                    return Err(invalid(format!(
                        "unknown host profile {profile:?}; supported profile: cli"
                    )));
                }
            }
            let mut seen = std::collections::BTreeSet::new();
            for import in &host.imports {
                let key = (&import.module, &import.name);
                if !seen.insert(key) {
                    return Err(invalid(format!(
                        "duplicate host import '{}.{}'",
                        import.module, import.name
                    )));
                }
                let supported = import.module == "memobits:console"
                    && match import.name.as_str() {
                        "write_i32" => {
                            import.params == [HostValueType::I32]
                                && import.result == HostValueType::Unit
                        }
                        "read_scalar" => {
                            import.params.is_empty() && import.result == HostValueType::U32
                        }
                        "write_scalar" => {
                            import.params == [HostValueType::U32]
                                && import.result == HostValueType::Unit
                        }
                        "write_str" => {
                            import.params == [HostValueType::String]
                                && import.result == HostValueType::Unit
                        }
                        "read_into" => {
                            import.params == [HostValueType::Bytes]
                                && import.result == HostValueType::U32
                        }
                        "read_line_into" => {
                            import.params == [HostValueType::Bytes]
                                && import.result == HostValueType::I32
                        }
                        "read_line" => {
                            import.params.is_empty() && import.result == HostValueType::OptionString
                        }
                        _ => false,
                    };
                if !supported {
                    return Err(invalid(format!(
                        "unsupported host import '{}.{}'; supported CLI console signatures are write_i32(i32) -> unit, read_scalar() -> u32, write_scalar(u32) -> unit, write_str(string) -> unit, read_line() -> string?, read_into(bytes) -> u32, and read_line_into(bytes) -> i32",
                        import.module, import.name
                    )));
                }
            }
        }
        if self.package.name.trim().is_empty() {
            return Err(invalid("package.name must not be empty"));
        }
        if self
            .package
            .version
            .as_ref()
            .is_some_and(|v| v.trim().is_empty())
        {
            return Err(invalid("package.version must not be empty"));
        }
        if self.package.src.as_os_str().is_empty() {
            return Err(invalid("package.src must not be empty"));
        }
        if self.package.entry.as_ref().is_some_and(|v| !definition(v)) {
            return Err(invalid("package.entry must be a definition path"));
        }
        if self.package.entry.is_none() && self.export.is_empty() {
            return Err(invalid("package requires an entry or at least one export"));
        }
        for (table, mappings) in [("export", &self.export), ("prelude", &self.prelude)] {
            for (alias, target) in mappings {
                if !identifier(alias) || !definition(target) {
                    return Err(invalid(format!(
                        "invalid {table} mapping {alias:?} -> {target:?}"
                    )));
                }
            }
        }
        for (name, dependency) in &self.dependencies {
            if !identifier(name) {
                return Err(invalid(format!("invalid dependency name {name:?}")));
            }
            if dependency.src.trim().is_empty() {
                return Err(invalid(format!(
                    "dependency {name:?} requires nonempty type and src"
                )));
            }
            let mut selected = std::collections::BTreeSet::new();
            for name in &dependency.import {
                if !definition(name) || !selected.insert(name) {
                    return Err(invalid("dependency import paths must be valid and unique"));
                }
            }
        }
        Ok(())
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Module {
    /// Source-root-relative module name, for example `math::vector`.
    pub name: String,
    /// Canonical source path.
    pub path: PathBuf,
}
#[derive(Debug)]
pub struct Project {
    pub manifest_path: PathBuf,
    pub source_root: PathBuf,
    pub manifest: Manifest,
    pub modules: Vec<Module>,
}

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

#[derive(Clone, Debug, PartialEq, Eq)]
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
    pub namespace_for_module: BTreeMap<String, String>,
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
    /// marked `external = true`. The map is keyed by each dependency manifest's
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
        Self::load_internal(root, source_overrides, BTreeMap::new(), true)
    }

    /// Load source overrides and prebuilt artifacts for `external = true`
    /// source dependencies in one graph.
    pub fn load_with_source_overrides_and_external_artifacts(
        root: Project,
        source_overrides: BTreeMap<PathBuf, String>,
        external_source_artifacts: BTreeMap<PathBuf, ExternalSourceArtifact>,
    ) -> Result<Self, Error> {
        Self::load_internal(root, source_overrides, external_source_artifacts, true)
    }

    fn load_internal(
        root: Project,
        source_overrides: BTreeMap<PathBuf, String>,
        external_source_artifacts: BTreeMap<PathBuf, ExternalSourceArtifact>,
        require_external_source_artifacts: bool,
    ) -> Result<Self, Error> {
        let root = Arc::new(root);
        let mut loader = GraphLoader {
            active: Vec::new(),
            loaded: BTreeMap::new(),
            identities: BTreeMap::new(),
            selections: BTreeMap::new(),
            source_overrides,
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
        let modules = self.source_modules();
        let mut exports = BTreeMap::new();
        append_export_map(&self.root, "", &mut exports);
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
            if export
                .signature
                .parameters
                .iter()
                .any(|parameter| package_abi_contains_list(&parameter.ty))
                || export
                    .signature
                    .result
                    .as_ref()
                    .is_some_and(package_abi_contains_list)
            {
                if !source.contains("use alloc::List;") {
                    source.push_str("use alloc::List;\n");
                }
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
        let mut package_for_module = BTreeMap::new();
        let mut namespace_for_module = BTreeMap::new();
        let mut preludes = BTreeMap::new();
        for module in &modules {
            package_for_module.insert(module.name.clone(), package_key(&module.package));
            namespace_for_module.insert(module.name.clone(), module.namespace.clone());
            if let Some(node) = package_at_namespace(&self.root, &module.namespace) {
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
            namespace_for_module,
            package_namespaces,
            preludes,
        }
    }
}

fn package_abi_contains_list(ty: &memobits_package_abi::ValueType) -> bool {
    ty.contains_list()
}

fn package_abi_type_name(ty: &memobits_package_abi::ValueType, namespace: &str) -> String {
    use memobits_package_abi::ValueType;
    match ty {
        ValueType::Unit => "()".into(),
        ValueType::String => "string".into(),
        ValueType::List(element) => format!("List<{}>", package_abi_type_name(element, namespace)),
        ValueType::Array { element, length } => {
            format!(
                "array<{}, {length}>",
                package_abi_type_name(element, namespace)
            )
        }
        ValueType::Record { module, name }
        | ValueType::BorrowedStringOptionRecord { module, name, .. } => {
            if module.is_empty() {
                format!("{namespace}::{name}")
            } else {
                format!("{namespace}::{module}::{name}")
            }
        }
        ValueType::Enum { module, name }
        | ValueType::BorrowedStringOptionEnum { module, name, .. } => {
            if module.is_empty() {
                format!("{namespace}::{name}")
            } else {
                format!("{namespace}::{module}::{name}")
            }
        }
        ValueType::BorrowedStringOption { .. } => "(borrow string)?".into(),
        ValueType::BorrowedStringOptionChain { depth, .. } => {
            format!(
                "{}(borrow string)?{}",
                "(".repeat(*depth as usize - 1),
                ")?".repeat(*depth as usize - 1)
            )
        }
        ValueType::BorrowedStringOptionArray { depth, length, .. } => {
            let mut element = "(borrow string)?".to_owned();
            for _ in 1..*depth {
                element = format!("({element})?");
            }
            format!("array<{element}, {length}>")
        }
        ValueType::BorrowedStringOptionField { depth } => format!(
            "{}borrow string{}",
            "(".repeat(*depth as usize),
            ")?".repeat(*depth as usize)
        ),
        ValueType::Bool => "bool".into(),
        ValueType::Char => "char".into(),
        ValueType::I8 => "i8".into(),
        ValueType::I16 => "i16".into(),
        ValueType::I32 => "i32".into(),
        ValueType::I64 => "i64".into(),
        ValueType::U8 => "u8".into(),
        ValueType::U16 => "u16".into(),
        ValueType::U32 => "u32".into(),
        ValueType::U64 => "u64".into(),
        ValueType::F32 => "f32".into(),
        ValueType::F64 => "f64".into(),
    }
}

fn append_record_source(
    sources: &mut BTreeMap<String, String>,
    declared: &mut std::collections::BTreeSet<String>,
    namespace: &str,
    _record: &memobits_package_abi::PackageType,
    types: &[memobits_package_abi::PackageType],
) {
    for record in types {
        let identity = format!("{namespace}::{}::{}", record.module, record.name);
        if !declared.insert(identity) {
            continue;
        }
        let module_name = if record.module.is_empty() {
            namespace.to_owned()
        } else {
            format!("{namespace}::{}", record.module)
        };
        let source = sources.entry(module_name).or_default();
        if record.fields.iter().any(|field| field.ty.contains_list())
            && !source.contains("use alloc::List;")
        {
            source.push_str("use alloc::List;\n");
        }
        source.push_str(&format!(
            "pub type {} {{ {} }}\n",
            record.name,
            record
                .fields
                .iter()
                .map(|field| format!(
                    "{}{}: {}",
                    if field.public { "pub " } else { "" },
                    field.name,
                    package_abi_type_name(&field.ty, namespace)
                ))
                .collect::<Vec<_>>()
                .join(", ")
        ));
    }
}

fn append_enum_source(
    sources: &mut BTreeMap<String, String>,
    declared: &mut std::collections::BTreeSet<String>,
    namespace: &str,
    _enumeration: &memobits_package_abi::PackageEnum,
    enums: &[memobits_package_abi::PackageEnum],
) {
    for enumeration in enums {
        let identity = format!("{namespace}::{}::{}", enumeration.module, enumeration.name);
        if !declared.insert(identity) {
            continue;
        }
        let module_name = if enumeration.module.is_empty() {
            namespace.to_owned()
        } else {
            format!("{namespace}::{}", enumeration.module)
        };
        let source = sources.entry(module_name).or_default();
        if enumeration
            .variants
            .iter()
            .flat_map(|variant| &variant.fields)
            .any(|field| field.ty.contains_list())
            && !source.contains("use alloc::List;")
        {
            source.push_str("use alloc::List;\n");
        }
        source.push_str(&format!(
            "pub type {} [ {} ]\n",
            enumeration.name,
            enumeration
                .variants
                .iter()
                .map(|variant| {
                    if variant.fields.is_empty() {
                        variant.name.clone()
                    } else {
                        format!(
                            "{}({})",
                            variant.name,
                            variant
                                .fields
                                .iter()
                                .map(|field| package_abi_type_name(&field.ty, namespace))
                                .collect::<Vec<_>>()
                                .join(", ")
                        )
                    }
                })
                .collect::<Vec<_>>()
                .join(", ")
        ));
    }
}

fn append_binary_exports(
    node: &PackageNode,
    namespace: &str,
    output: &mut Vec<BinaryPackageExport>,
) {
    for (alias, dependency) in &node.dependencies {
        let child_namespace = if namespace.is_empty() {
            alias.clone()
        } else {
            format!("{namespace}::{alias}")
        };
        match dependency {
            PackageDependency::Source { package, .. } => {
                append_binary_exports(package, &child_namespace, output);
            }
            PackageDependency::Binary {
                imports, interface, ..
            } => {
                let package = PackageIdentity {
                    name: interface.package.name.clone(),
                    version: interface.package.version.clone(),
                };
                for export in &interface.exports {
                    if imports.is_empty() || imports.iter().any(|target| target == &export.target) {
                        output.push(BinaryPackageExport {
                            dependency_alias: child_namespace.clone(),
                            export_alias: export.alias.clone(),
                            path: format!("{child_namespace}::{}", export.target),
                            package: package.clone(),
                            wasm_module: format!("memobits:package:{}", package_key(&package)),
                            signature: export.signature.clone(),
                            types: interface.types.clone(),
                            enums: interface.enums.clone(),
                        });
                    }
                }
            }
        }
    }
}

fn append_binary_type_exports(
    node: &PackageNode,
    namespace: &str,
    output: &mut Vec<BinaryPackageTypeExport>,
) {
    for (alias, dependency) in &node.dependencies {
        let child_namespace = if namespace.is_empty() {
            alias.clone()
        } else {
            format!("{namespace}::{alias}")
        };
        match dependency {
            PackageDependency::Source { package, .. } => {
                append_binary_type_exports(package, &child_namespace, output);
            }
            PackageDependency::Binary {
                imports, interface, ..
            } => {
                let package = PackageIdentity {
                    name: interface.package.name.clone(),
                    version: interface.package.version.clone(),
                };
                for export in &interface.type_exports {
                    if imports.is_empty() || imports.iter().any(|target| target == &export.target) {
                        let (module, name) = export
                            .target
                            .rsplit_once("::")
                            .unwrap_or(("", export.target.as_str()));
                        let record = interface
                            .types
                            .iter()
                            .find(|record| record.module == module && record.name == name)
                            .cloned();
                        let enumeration = interface
                            .enums
                            .iter()
                            .find(|enumeration| {
                                enumeration.module == module && enumeration.name == name
                            })
                            .cloned();
                        if record.is_none() && enumeration.is_none() {
                            continue;
                        }
                        output.push(BinaryPackageTypeExport {
                            dependency_alias: child_namespace.clone(),
                            export_alias: export.alias.clone(),
                            path: format!("{child_namespace}::{}", export.target),
                            package: package.clone(),
                            wasm_module: format!("memobits:package:{}", package_key(&package)),
                            record,
                            enumeration,
                            types: interface.types.clone(),
                            enums: interface.enums.clone(),
                        });
                    }
                }
            }
        }
    }
}

fn append_binary_artifacts(
    node: &PackageNode,
    namespace: &str,
    output: &mut Vec<BinaryPackageArtifact>,
) {
    for (alias, dependency) in &node.dependencies {
        let child_namespace = if namespace.is_empty() {
            alias.clone()
        } else {
            format!("{namespace}::{alias}")
        };
        match dependency {
            PackageDependency::Source { package, .. } => {
                append_binary_artifacts(package, &child_namespace, output);
            }
            PackageDependency::Binary {
                path,
                bytes,
                external,
                imports,
                interface,
                ..
            } => {
                let package = PackageIdentity {
                    name: interface.package.name.clone(),
                    version: interface.package.version.clone(),
                };
                let mut selected_exports = interface
                    .exports
                    .iter()
                    .filter(|export| {
                        imports.is_empty() || imports.iter().any(|target| target == &export.target)
                    })
                    .map(|export| export.alias.clone())
                    .collect::<Vec<_>>();
                selected_exports.sort();
                append_bundled_binary_artifact(
                    output,
                    BinaryPackageArtifact {
                        dependency_alias: child_namespace.clone(),
                        aliases: vec![child_namespace.clone()],
                        wasm_module: format!("memobits:package:{}", package_key(&package)),
                        selected_exports,
                        external: *external,
                        bytes: bytes.clone(),
                        artifact_path: Some(path.clone()),
                    },
                );
            }
        }
    }
}

fn append_bundled_binary_artifact(
    output: &mut Vec<BinaryPackageArtifact>,
    artifact: BinaryPackageArtifact,
) {
    let embedded = memobits_package_abi::bundled_dependencies(&artifact.bytes)
        .expect("binary artifacts are validated when the package graph loads");
    output.push(artifact);
    for dependency in embedded {
        let dependency_alias = dependency
            .module
            .strip_prefix("memobits:package:")
            .unwrap_or(&dependency.module)
            .to_owned();
        append_bundled_binary_artifact(
            output,
            BinaryPackageArtifact {
                aliases: vec![dependency_alias.clone()],
                dependency_alias,
                wasm_module: dependency.module,
                selected_exports: dependency.exports,
                external: false,
                bytes: dependency.wasm,
                artifact_path: None,
            },
        );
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

fn package_key(identity: &PackageIdentity) -> String {
    match &identity.version {
        Some(version) => format!("{}@{version}", identity.name),
        None => identity.name.clone(),
    }
}

fn qualify_package_path(namespace: &str, path: &str, exports: &BTreeMap<String, String>) -> String {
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

struct GraphLoader {
    active: Vec<(PathBuf, String)>,
    loaded: BTreeMap<PathBuf, Arc<PackageNode>>,
    identities: BTreeMap<PackageIdentity, PathBuf>,
    selections: BTreeMap<PackageIdentity, std::collections::BTreeSet<String>>,
    source_overrides: BTreeMap<PathBuf, String>,
    external_source_artifacts: BTreeMap<PathBuf, ExternalSourceArtifact>,
    require_external_source_artifacts: bool,
}

impl GraphLoader {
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
                    let dependency_project = load_source_project(&dependency_path)?;
                    let identity = PackageIdentity {
                        name: dependency_project.manifest.package.name.clone(),
                        version: dependency_project.manifest.package.version.clone(),
                    };
                    let selection: std::collections::BTreeSet<String> =
                        if dependency.import.is_empty() {
                            dependency_project
                                .manifest
                                .export
                                .values()
                                .cloned()
                                .collect()
                        } else {
                            dependency.import.iter().cloned().collect()
                        };
                    for selected in &selection {
                        if !dependency_project
                            .manifest
                            .export
                            .values()
                            .any(|target| target == selected)
                        {
                            return Err(invalid(format!(
                                "dependency '{alias}' selects missing export '{selected}'"
                            )));
                        }
                        validate_public_export(
                            &dependency_project,
                            selected,
                            &self.source_overrides,
                        )
                        .map_err(|reason| {
                            invalid(format!(
                                "dependency '{alias}' cannot import export '{selected}': {reason}"
                            ))
                        })?;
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
                    if dependency.external
                        && self.require_external_source_artifacts
                        && !self
                            .external_source_artifacts
                            .contains_key(&dependency_project.manifest_path)
                    {
                        return Err(invalid(format!(
                            "external source dependency '{alias}' has not been compiled to a package artifact"
                        )));
                    }
                    if dependency.external
                        && self
                            .external_source_artifacts
                            .contains_key(&dependency_project.manifest_path)
                    {
                        let artifact =
                            &self.external_source_artifacts[&dependency_project.manifest_path];
                        let interface = memobits_package_abi::PackageInterface::from_wasm(&artifact.bytes)
                            .map_err(|error| invalid(format!(
                                "external source dependency '{alias}' has invalid package interface metadata: {error}"
                            )))?;
                        interface.validate_wasm(&artifact.bytes).map_err(|error| invalid(format!(
                            "external source dependency '{alias}' does not match its package interface: {error}"
                        )))?;
                        if interface.package.name != identity.name
                            || interface.package.version != identity.version
                        {
                            return Err(invalid(format!(
                                "external source dependency '{alias}' artifact identity does not match its source manifest"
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
                                    "external source dependency '{alias}' artifact is missing selected export '{selected}'"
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
                            external: true,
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
        self.active.pop();
        let node = Arc::new(PackageNode {
            project,
            dependencies,
        });
        self.loaded.insert(manifest_path, Arc::clone(&node));
        Ok(node)
    }
}

/// Validate the actual declaration behind a manifest export. Dependency
/// selections are public API boundaries, so a manifest entry alone must not
/// make a private or unsupported declaration importable.
fn validate_public_export(
    project: &Project,
    target: &str,
    source_overrides: &BTreeMap<PathBuf, String>,
) -> Result<(), String> {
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
        return Err("only top-level function and type exports are supported".into());
    }
    let text = if let Some(text) = source_overrides.get(&module.path) {
        text.clone()
    } else {
        fs::read_to_string(&module.path)
            .map_err(|error| format!("{}: {error}", module.path.display()))?
    };
    let parsed = memobits_syntax::parse(memobits_diagnostics::SourceId(0), &text);
    if !parsed.diagnostics.is_empty() {
        return Err(format!("module '{}' has syntax errors", module.name));
    }
    let declaration = parsed.module.items.iter().find(|item| match &item.kind {
        memobits_syntax::ItemKind::Function { name: found, .. }
        | memobits_syntax::ItemKind::Type { name: found, .. } => found == name,
        _ => false,
    });
    match declaration.map(|item| &item.kind) {
        Some(memobits_syntax::ItemKind::Function { public: true, .. })
        | Some(memobits_syntax::ItemKind::Type { public: true, .. }) => Ok(()),
        Some(memobits_syntax::ItemKind::Function { .. })
        | Some(memobits_syntax::ItemKind::Type { .. }) => Err("declaration is private".into()),
        _ => Err("target is not a public function or type".into()),
    }
}

fn load_source_project(path: &Path) -> Result<Project, Error> {
    if path.is_dir() {
        return Project::load(path, None);
    }
    let canonical = fs::canonicalize(path).map_err(|error| io(path, error))?;
    if !canonical.is_file() {
        return Err(invalid(format!(
            "source dependency is not a manifest or directory: {}",
            canonical.display()
        )));
    }
    let parent = canonical.parent().expect("canonical manifest has a parent");
    let name = canonical
        .file_name()
        .expect("canonical manifest has a filename");
    Project::load(parent, Some(Path::new(name)))
}

impl Project {
    /// Resolve a relative override against `directory`; source paths are relative
    /// to the selected manifest's parent, independently of the process directory.
    pub fn load(
        directory: impl AsRef<Path>,
        manifest_override: Option<&Path>,
    ) -> Result<Self, Error> {
        let selected = directory
            .as_ref()
            .join(manifest_override.unwrap_or(Path::new(DEFAULT_MANIFEST)));
        let manifest_path = fs::canonicalize(&selected).map_err(|e| io(&selected, e))?;
        let text = fs::read_to_string(&manifest_path).map_err(|e| io(&manifest_path, e))?;
        let manifest = Manifest::parse(&text)?;
        let source = manifest_path
            .parent()
            .expect("canonical manifest has a parent")
            .join(&manifest.package.src);
        let source_root = fs::canonicalize(&source).map_err(|e| io(&source, e))?;
        let modules = discover_modules(&source_root)?;
        Ok(Self {
            manifest_path,
            source_root,
            manifest,
            modules,
        })
    }
}

/// Inventory `.mb` files recursively. Every path component must be an ASCII
/// identifier. Symlinks are rejected to avoid loops, aliases and root escapes.
/// `a.mb` and `a/b.mb` map to `a` and `a::b`; there is no special `mod.mb` rule.
pub fn discover_modules(root: impl AsRef<Path>) -> Result<Vec<Module>, Error> {
    let supplied = root.as_ref();
    let root = fs::canonicalize(supplied).map_err(|e| io(supplied, e))?;
    if !root.is_dir() {
        return Err(invalid(format!(
            "source root is not a directory: {}",
            root.display()
        )));
    }
    let mut modules = Vec::new();
    visit(&root, &root, &mut modules)?;
    modules.sort_by(|a, b| a.name.cmp(&b.name));
    Ok(modules)
}
fn visit(root: &Path, directory: &Path, modules: &mut Vec<Module>) -> Result<(), Error> {
    let mut entries = fs::read_dir(directory)
        .map_err(|e| io(directory, e))?
        .collect::<Result<Vec<_>, _>>()
        .map_err(|e| io(directory, e))?;
    entries.sort_by_key(|e| e.file_name());
    for entry in entries {
        let path = entry.path();
        let kind = entry.file_type().map_err(|e| io(&path, e))?;
        if kind.is_symlink() {
            return Err(invalid(format!(
                "source symlinks are unsupported: {}",
                path.display()
            )));
        }
        if kind.is_dir() {
            visit(root, &path, modules)?;
        } else if kind.is_file() && path.extension().is_some_and(|e| e == "mb") {
            let relative = path
                .strip_prefix(root)
                .expect("visited path is within source root")
                .with_extension("");
            let parts = relative
                .iter()
                .map(|p| p.to_str().filter(|s| identifier(s)))
                .collect::<Option<Vec<_>>>()
                .ok_or_else(|| invalid(format!("invalid module path: {}", path.display())))?;
            modules.push(Module {
                name: parts.join("::"),
                path,
            });
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::{SystemTime, UNIX_EPOCH};

    fn wasm_for_interface(interface: &memobits_package_abi::PackageInterface) -> Vec<u8> {
        wasm_for_interface_with_extra_export(interface, None)
    }

    fn wasm_for_interface_with_extra_export(
        interface: &memobits_package_abi::PackageInterface,
        extra_export: Option<&str>,
    ) -> Vec<u8> {
        use memobits_package_abi::ValueType;
        use wasm_encoder::{
            CodeSection, ExportKind, ExportSection, Function, FunctionSection, Instruction,
            Module as WasmModule, TypeSection, ValType,
        };

        let export = &interface.exports[0];
        let to_wasm = |ty: ValueType| match ty {
            ValueType::Unit
            | ValueType::String
            | ValueType::List(_)
            | ValueType::Array { .. }
            | ValueType::Record { .. }
            | ValueType::Enum { .. }
            | ValueType::BorrowedStringOption { .. }
            | ValueType::BorrowedStringOptionChain { .. }
            | ValueType::BorrowedStringOptionField { .. }
            | ValueType::BorrowedStringOptionRecord { .. }
            | ValueType::BorrowedStringOptionArray { .. }
            | ValueType::BorrowedStringOptionEnum { .. }
            | ValueType::Bool
            | ValueType::Char
            | ValueType::I8
            | ValueType::I16
            | ValueType::I32
            | ValueType::U8
            | ValueType::U16
            | ValueType::U32 => ValType::I32,
            ValueType::I64 | ValueType::U64 => ValType::I64,
            ValueType::F32 => ValType::F32,
            ValueType::F64 => ValType::F64,
        };
        let mut parameters = export
            .signature
            .parameters
            .iter()
            .map(|parameter| match parameter.access {
                memobits_package_abi::ParameterAccess::Owned => to_wasm(parameter.ty.clone()),
                memobits_package_abi::ParameterAccess::Borrow
                | memobits_package_abi::ParameterAccess::Share => ValType::I32,
            })
            .collect::<Vec<_>>();
        let result_type = export.signature.result.clone();
        if result_type
            .as_ref()
            .is_some_and(ValueType::is_owned_aggregate)
        {
            parameters.push(ValType::I32);
            if result_type.as_ref().is_some_and(|ty| {
                ty.borrowed_string_option().is_some()
                    || ty.borrowed_string_record().is_some()
                    || ty.borrowed_string_array().is_some()
                    || ty.borrowed_string_enum().is_some()
            }) {
                parameters.push(ValType::I32);
            }
        }
        let results = if result_type
            .as_ref()
            .is_some_and(ValueType::is_owned_aggregate)
        {
            Vec::new()
        } else {
            result_type.map(to_wasm).into_iter().collect::<Vec<_>>()
        };
        let mut module = WasmModule::new();
        let mut types = TypeSection::new();
        types.ty().function(parameters.clone(), results.clone());
        module.section(&types);
        let mut functions = FunctionSection::new();
        functions.function(0);
        module.section(&functions);
        let mut exports = ExportSection::new();
        exports.export(&export.alias, ExportKind::Func, 0);
        if let Some(extra_export) = extra_export {
            exports.export(extra_export, ExportKind::Func, 0);
        }
        module.section(&exports);
        let mut body = Function::new([]);
        if let Some(result) = results.first() {
            if parameters.first() == Some(result) {
                body.instruction(&Instruction::LocalGet(0));
            } else {
                match result {
                    ValType::I32 => {
                        body.instruction(&Instruction::I32Const(0));
                    }
                    ValType::I64 => {
                        body.instruction(&Instruction::I64Const(0));
                    }
                    ValType::F32 => {
                        body.instruction(&Instruction::F32Const(0.0.into()));
                    }
                    ValType::F64 => {
                        body.instruction(&Instruction::F64Const(0.0.into()));
                    }
                    _ => unreachable!(),
                }
            }
        }
        body.instruction(&Instruction::End);
        let mut code = CodeSection::new();
        code.function(&body);
        module.section(&code);
        module.finish()
    }

    struct TempDir(PathBuf);

    impl TempDir {
        fn new() -> Self {
            let unique = SystemTime::now()
                .duration_since(UNIX_EPOCH)
                .unwrap()
                .as_nanos();
            let path = std::env::temp_dir()
                .join(format!("memobits-project-{}-{unique}", std::process::id()));
            fs::create_dir_all(&path).unwrap();
            Self(path)
        }

        fn project(&self, path: &str, name: &str, extra: &str) -> PathBuf {
            let root = self.0.join(path);
            fs::create_dir_all(root.join("src")).unwrap();
            fs::write(
                root.join("project.toml"),
                format!("[package]\nname='{name}'\nentry='main::run'\n{extra}"),
            )
            .unwrap();
            fs::write(root.join("src/main.mb"), "fn run() {}\n").unwrap();
            root
        }
    }

    impl Drop for TempDir {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    #[test]
    fn mandatory_dependency_fields_and_defaults() {
        let text = "[package]\nname='demo'\nentry='main::run'\n[dependencies.math]\ntype='binary'\nsrc='math.wasm'\nimport=[]\n";
        let m = Manifest::parse(text).unwrap();
        assert_eq!(m.package.src, Path::new("./src"));
        assert!(!m.dependencies["math"].external);
        for field in ["type='binary'\n", "src='math.wasm'\n", "import=[]\n"] {
            assert!(Manifest::parse(&text.replace(field, "")).is_err());
        }
    }
    #[test]
    fn dependency_imports_accept_qualified_names() {
        let text = "[package]\nname='demo'\nentry='main::run'\n[dependencies.math]\ntype='binary'\nsrc='math.wasm'\nimport=['cmp::Compare']\n";
        assert!(Manifest::parse(text).is_ok());
        assert!(Manifest::parse(&text.replace("cmp::Compare", "cmp::")).is_err());
        assert!(Manifest::parse(&text.replace("binary", "unknown")).is_err());
    }

    #[test]
    fn loads_local_source_and_binary_dependency_nodes() {
        let temp = TempDir::new();
        let dependency = temp.project(
            "geometry",
            "geometry",
            "[export]\nPoint='math::Point'\n\
             [dependencies.units]\ntype='source'\nsrc='../units'\nimport=[]\n",
        );
        fs::write(dependency.join("src/math.mb"), "pub type Point = i32;\n").unwrap();
        temp.project("units", "units", "");
        let binary = temp.0.join("codec.wasm");
        let interface = memobits_package_abi::PackageInterface::new(
            memobits_package_abi::PackageIdentity {
                name: "codec".into(),
                version: Some("2.1".into()),
            },
            vec![memobits_package_abi::PackageExport {
                alias: "encode".into(),
                target: "codec::encode".into(),
                signature: memobits_package_abi::FunctionSignature {
                    parameters: vec![memobits_package_abi::Parameter {
                        access: memobits_package_abi::ParameterAccess::Owned,
                        ty: memobits_package_abi::ValueType::U32,
                    }],
                    result: Some(memobits_package_abi::ValueType::U32),
                },
            }],
        )
        .unwrap();
        let wasm = wasm_for_interface(&interface);
        assert!(interface.validate_wasm(&wasm).is_ok());
        let wasm_with_unlisted_export =
            wasm_for_interface_with_extra_export(&interface, Some("debug"));
        assert!(interface
            .validate_wasm(&wasm_with_unlisted_export)
            .unwrap_err()
            .to_string()
            .contains("missing from the package interface"));
        fs::write(&binary, interface.append_to_wasm(&wasm).unwrap()).unwrap();
        let root = temp.project(
            "app",
            "app",
            "[dependencies.geometry]\ntype='source'\nsrc='../geometry'\nimport=['math::Point']\n\
             [dependencies.codec]\ntype='binary'\nsrc='../codec.wasm'\nimport=[]\nexternal=true\n",
        );
        let project = Project::load(&root, None).unwrap();
        let graph = PackageGraph::load(project).unwrap();
        let PackageDependency::Source {
            package, imports, ..
        } = &graph.root.dependencies["geometry"]
        else {
            panic!("expected source dependency");
        };
        assert_eq!(package.project.manifest.package.name, "geometry");
        assert_eq!(imports, &["math::Point"]);
        let PackageDependency::Binary {
            path,
            imports,
            external,
            interface,
            ..
        } = &graph.root.dependencies["codec"]
        else {
            panic!("expected binary dependency");
        };
        assert_eq!(path, &fs::canonicalize(binary).unwrap());
        assert!(imports.is_empty());
        assert!(*external);
        assert_eq!(interface.package.name, "codec");
        assert_eq!(interface.package.version.as_deref(), Some("2.1"));
        assert_eq!(interface.exports[0].target, "codec::encode");
        let compilation = graph.compilation();
        assert_eq!(compilation.binary_exports.len(), 1);
        assert_eq!(compilation.binary_exports[0].dependency_alias, "codec");
        assert_eq!(compilation.binary_exports[0].path, "codec::codec::encode");
        assert_eq!(compilation.binary_exports[0].package.name, "codec");
        assert_eq!(
            compilation.binary_exports[0].signature.result,
            Some(memobits_package_abi::ValueType::U32)
        );
        assert!(dependency.is_dir());

        let source_module = graph
            .source_modules()
            .into_iter()
            .find(|module| module.name == "geometry::math")
            .unwrap();
        assert_eq!(source_module.package.name, "geometry");
        assert_eq!(
            source_module.path,
            fs::canonicalize(dependency.join("src/math.mb")).unwrap()
        );
        let transitive_module = graph
            .source_modules()
            .into_iter()
            .find(|module| module.name == "geometry::units::main")
            .unwrap();
        assert_eq!(transitive_module.package.name, "units");
        assert_eq!(
            graph.source_exports(),
            vec![SourcePackageExport {
                dependency_alias: "geometry".into(),
                export_alias: "Point".into(),
                path: "geometry::math::Point".into(),
                package: PackageIdentity {
                    name: "geometry".into(),
                    version: None,
                },
            }]
        );
        let compilation = graph.compilation();
        assert_eq!(
            compilation
                .exports
                .get("geometry::Point")
                .map(String::as_str),
            Some("geometry::math::Point")
        );
        assert_eq!(
            compilation
                .package_for_module
                .get("geometry::math")
                .map(String::as_str),
            Some("geometry")
        );
        assert_eq!(
            compilation
                .namespace_for_module
                .get("geometry::units::main")
                .map(String::as_str),
            Some("geometry::units")
        );
        assert_eq!(
            compilation
                .project
                .modules
                .iter()
                .map(|module| module.name.as_str())
                .collect::<Vec<_>>(),
            [
                "codec::codec",
                "geometry::main",
                "geometry::math",
                "geometry::units::main",
                "main"
            ]
        );
    }

    #[test]
    fn rejects_source_dependency_cycles_and_duplicate_identities() {
        let temp = TempDir::new();
        let root = temp.project(
            "root",
            "root",
            "[dependencies.child]\ntype='source'\nsrc='../child'\nimport=[]\n",
        );
        temp.project(
            "child",
            "child",
            "[dependencies.root]\ntype='source'\nsrc='../root'\nimport=[]\n",
        );
        let cycle = PackageGraph::load(Project::load(&root, None).unwrap()).unwrap_err();
        assert!(cycle.to_string().contains("package dependency cycle"));

        let duplicate_root = temp.project(
            "duplicate-root",
            "duplicate-root",
            "[dependencies.first]\ntype='source'\nsrc='../first'\nimport=[]\n\
             [dependencies.second]\ntype='source'\nsrc='../second'\nimport=[]\n",
        );
        temp.project("first", "same", "");
        temp.project("second", "same", "");
        let duplicate =
            PackageGraph::load(Project::load(&duplicate_root, None).unwrap()).unwrap_err();
        assert!(duplicate
            .to_string()
            .contains("resolves to multiple manifests"));
    }

    #[test]
    fn rejects_missing_or_inconsistent_source_export_selections() {
        let temp = TempDir::new();
        let dependency = temp.project(
            "dep",
            "dep",
            "[export]\nValue='math::value'\nOther='math::other'\n",
        );
        fs::write(
            dependency.join("src/math.mb"),
            "pub fn value() {}\npub fn other() {}\n",
        )
        .unwrap();
        let missing_root = temp.project(
            "missing-root",
            "missing-root",
            "[dependencies.dep]\ntype='source'\nsrc='../dep'\nimport=['math::absent']\n",
        );
        let missing = PackageGraph::load(Project::load(&missing_root, None).unwrap()).unwrap_err();
        assert!(missing
            .to_string()
            .contains("selects missing export 'math::absent'"));

        let selection_root = temp.project(
            "selection-root",
            "selection-root",
            "[dependencies.first]\ntype='source'\nsrc='../dep'\nimport=[]\n\
             [dependencies.second]\ntype='source'\nsrc='../dep'\nimport=['math::value']\n",
        );
        let mismatch =
            PackageGraph::load(Project::load(&selection_root, None).unwrap()).unwrap_err();
        assert!(mismatch.to_string().contains("select different exports"));
    }

    #[test]
    fn source_dependencies_require_selected_exports_to_be_public_functions_or_types() {
        let temp = TempDir::new();
        let dependency = temp.project("dep", "dep", "[export]\nThing='api::Thing'\n");
        fs::write(dependency.join("src/api.mb"), "type Thing = i32;\n").unwrap();
        let root = temp.project(
            "root",
            "root",
            "[dependencies.dep]\ntype='source'\nsrc='../dep'\nimport=[]\n",
        );
        let error = PackageGraph::load(Project::load(&root, None).unwrap()).unwrap_err();
        assert!(error.to_string().contains("declaration is private"));

        fs::write(dependency.join("src/api.mb"), "pub const Thing: i32 = 1;\n").unwrap();
        let error = PackageGraph::load(Project::load(&root, None).unwrap()).unwrap_err();
        assert!(error.to_string().contains("not a public function or type"));

        fs::write(dependency.join("src/api.mb"), "pub type Thing = i32;\n").unwrap();
        assert!(PackageGraph::load(Project::load(&root, None).unwrap()).is_ok());
    }

    #[test]
    fn external_source_dependencies_require_a_prebuilt_package_artifact() {
        let temp = TempDir::new();
        temp.project("dependency", "dependency", "");
        let root = temp.project(
            "root",
            "root",
            "[dependencies.dependency]\ntype='source'\nsrc='../dependency'\nimport=[]\nexternal=true\n",
        );
        let error = PackageGraph::load(Project::load(&root, None).unwrap()).unwrap_err();
        assert!(error
            .to_string()
            .contains("has not been compiled to a package artifact"));
    }

    #[test]
    fn binary_dependencies_require_valid_metadata_and_selected_targets() {
        let temp = TempDir::new();
        let binary = temp.0.join("codec.wasm");
        fs::write(&binary, b"not wasm").unwrap();
        let root = temp.project(
            "root",
            "root",
            "[dependencies.codec]\ntype='binary'\nsrc='../codec.wasm'\nimport=[]\n",
        );
        let error = PackageGraph::load(Project::load(&root, None).unwrap()).unwrap_err();
        assert!(error
            .to_string()
            .contains("invalid package interface metadata"));

        let interface = memobits_package_abi::PackageInterface::new(
            memobits_package_abi::PackageIdentity {
                name: "codec".into(),
                version: Some("1".into()),
            },
            vec![memobits_package_abi::PackageExport {
                alias: "encode".into(),
                target: "api::encode".into(),
                signature: memobits_package_abi::FunctionSignature {
                    parameters: Vec::new(),
                    result: None,
                },
            }],
        )
        .unwrap();
        let wasm = wasm_for_interface(&interface);
        fs::write(&binary, interface.append_to_wasm(&wasm).unwrap()).unwrap();
        fs::write(
            root.join("project.toml"),
            "[package]\nname='root'\nentry='main::run'\n\
             [dependencies.codec]\ntype='binary'\nsrc='../codec.wasm'\nimport=['api::missing']\n",
        )
        .unwrap();
        let error = PackageGraph::load(Project::load(&root, None).unwrap()).unwrap_err();
        assert!(error
            .to_string()
            .contains("selects missing export 'api::missing'"));

        let mut mismatched = interface;
        mismatched.exports[0].signature.result = Some(memobits_package_abi::ValueType::I32);
        fs::write(&binary, mismatched.append_to_wasm(&wasm).unwrap()).unwrap();
        fs::write(
            root.join("project.toml"),
            "[package]\nname='root'\nentry='main::run'\n\
             [dependencies.codec]\ntype='binary'\nsrc='../codec.wasm'\nimport=['api::encode']\n",
        )
        .unwrap();
        let error = PackageGraph::load(Project::load(&root, None).unwrap()).unwrap_err();
        assert!(error
            .to_string()
            .contains("does not match its package interface"));
    }
    #[test]
    fn validates_roots_aliases_and_typos() {
        assert!(Manifest::parse("[package]\nname='demo'").is_err());
        assert!(Manifest::parse("[package]\nname='demo'\n[export]\nVector='math::Vec'").is_ok());
        assert!(Manifest::parse("[package]\nname='demo'\nentry='main::' ").is_err());
        assert!(Manifest::parse("[package]\nname='demo'\nentry='main::run'\nscr='src'").is_err());
    }
    #[test]
    fn build_stack_size_defaults_and_validates() {
        let base = "[package]\nname='demo'\nentry='main::run'\n";
        assert_eq!(Manifest::parse(base).unwrap().stack_size(), 1_048_576);
        let with = |v: &str| Manifest::parse(&format!("{base}[build]\nstack_size={v}\n"));
        assert_eq!(with("4194304").unwrap().stack_size(), 4_194_304);
        assert_eq!(with("4096").unwrap().stack_size(), 4096);
        assert_eq!(with("268435456").unwrap().stack_size(), MAX_STACK_SIZE);
        for bad in ["0", "-16", "4080", "4100", "268435472", "99999999999"] {
            assert!(matches!(with(bad), Err(Error::Build(_))), "{bad}");
        }
        assert!(matches!(with("'big'"), Err(Error::Toml(_))));
        assert!(matches!(with("1.5"), Err(Error::Toml(_))));
        assert!(Manifest::parse(&format!("{base}[build]\nstack=1\n")).is_err());
        assert_eq!(
            Manifest::parse(&format!("{base}[build]\n"))
                .unwrap()
                .stack_size(),
            DEFAULT_STACK_SIZE
        );
    }

    #[test]
    fn local_lock_is_stable_round_trips_and_tracks_source_inputs() {
        let temp = TempDir::new();
        temp.project("geometry", "geometry", "[export]\npoint='main::point'\n");
        fs::write(
            temp.0.join("geometry/src/main.mb"),
            "pub fn point() -> i32 { 42 }\n",
        )
        .unwrap();
        let root = temp.project(
            "app",
            "app",
            "[dependencies.geometry]\ntype='source'\nsrc='../geometry'\nimport=['main::point']\n",
        );
        let graph = PackageGraph::load(Project::load(&root, None).unwrap()).unwrap();
        let lock = Lockfile::from_graph(&graph).unwrap();
        assert_eq!(lock.format_version, LOCK_FORMAT_VERSION);
        assert_eq!(lock.packages.len(), 2);
        assert_eq!(lock.dependencies.len(), 1);
        assert_eq!(lock.dependencies[0].source, "../geometry");
        assert_eq!(lock.dependencies[0].imports, ["main::point"]);
        let encoded = lock.encode().unwrap();
        assert_eq!(Lockfile::decode(&encoded).unwrap(), lock);
        assert_eq!(
            Lockfile::from_graph(&graph).unwrap().encode().unwrap(),
            encoded
        );

        fs::write(
            temp.0.join("geometry/src/main.mb"),
            "pub fn point() -> i32 { 43 }\n",
        )
        .unwrap();
        let changed = PackageGraph::load(Project::load(&root, None).unwrap()).unwrap();
        let changed_lock = Lockfile::from_graph(&changed).unwrap();
        let old_geometry = lock
            .packages
            .iter()
            .find(|package| package.identity.name == "geometry")
            .unwrap();
        let new_geometry = changed_lock
            .packages
            .iter()
            .find(|package| package.identity.name == "geometry")
            .unwrap();
        assert_ne!(old_geometry.inputs_sha256, new_geometry.inputs_sha256);
    }
}
