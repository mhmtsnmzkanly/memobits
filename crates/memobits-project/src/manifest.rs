use serde::Deserialize;
use std::{
    collections::BTreeMap,
    fmt,
    path::{Path, PathBuf},
};

pub const DEFAULT_MANIFEST: &str = "project.toml";

/// Default `[host.<name>].stack_size`: 1 MiB.
pub const DEFAULT_STACK_SIZE: u32 = 1024 * 1024;
/// Smallest accepted `[host.<name>].stack_size`: 4 KiB.
pub const MIN_STACK_SIZE: u32 = 4 * 1024;
/// Largest accepted `[host.<name>].stack_size`: 256 MiB. Together with the reserved
/// low addresses this stays far below the 4 GiB limit of a 32-bit memory and
/// leaves room for static data and the heap.
pub const MAX_STACK_SIZE: u32 = 256 * 1024 * 1024;
/// `[host.<name>].stack_size` must be a multiple of this many bytes.
pub const STACK_SIZE_ALIGNMENT: u32 = 16;

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Manifest {
    pub package: Package,
    pub export: BTreeMap<String, String>,
    pub prelude: BTreeMap<String, String>,
    pub dependencies: BTreeMap<String, Dependency>,
    pub build: Build,
    pub host: Option<Host>,
}

/// Selected host policy and available signatures.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Host {
    pub profile: Option<String>,
    pub permissions: crate::Permissions,
    pub strip: bool,
    pub custom: BTreeMap<String, HostImport>,
}

/// One typed host function import enabled by the selected profile.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct HostImport {
    pub module: String,
    pub name: String,
    pub params: Vec<HostValueType>,
    pub result: HostValueType,
}

pub use memobits_core::host::HostValueType;

/// Memory settings selected for one host.
#[derive(Debug, Clone, Default, PartialEq, Eq, Hash)]
pub struct Build {
    /// Size of the stack in bytes. Kept signed so a negative value reaches
    /// validation with a clear message; see [`Manifest::stack_size`].
    pub stack_size: Option<i64>,
    /// Allow guest memory growth and allocation-gated APIs. Enabled by default.
    pub alloc: Option<bool>,
    /// Additional 64 KiB pages for fixed-mode modules. If omitted, the CLI
    /// estimates reachable constant List capacity requests and falls back to
    /// one page when none are known.
    pub fixed_heap_pages: Option<u32>,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Package {
    pub name: String,
    pub version: Option<String>,
    pub entry: Option<String>,
    pub src: PathBuf,
}

#[derive(Debug, Clone, Deserialize, PartialEq, Eq, Hash)]
#[serde(deny_unknown_fields)]
pub struct Dependency {
    #[serde(rename = "type")]
    pub kind: DependencyKind,
    #[serde(rename = "path")]
    pub src: String,
    /// An empty list selects every public export; omission is an error.
    pub import: Vec<String>,
    #[serde(default)]
    pub external: bool,
    #[serde(default)]
    pub memory: DependencyMemory,
}

#[derive(Debug, Default, Clone, Copy, Deserialize, PartialEq, Eq, Hash)]
#[serde(rename_all = "lowercase")]
pub enum DependencyMemory {
    #[default]
    Auto,
    Internal,
    Isolated,
}

impl Dependency {
    pub fn resolved_memory(&self) -> memobits_package_abi::artifact::Memory {
        use memobits_package_abi::artifact::Memory;
        match self.memory {
            DependencyMemory::Internal => Memory::Internal,
            DependencyMemory::Auto if self.kind == DependencyKind::Source && !self.external => {
                Memory::Internal
            }
            _ => Memory::Isolated,
        }
    }

    pub fn isolated(&self) -> bool {
        self.resolved_memory() == memobits_package_abi::artifact::Memory::Isolated
    }
}

/// Source dependencies identify manifest-bearing packages; binary dependencies
/// identify compiled artifacts. Locations remain opaque until dependency loading.
#[derive(Debug, Clone, Copy, Deserialize, PartialEq, Eq, Hash)]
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
    /// A host memory setting is out of range or malformed.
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
pub(crate) fn io(path: &Path, source: std::io::Error) -> Error {
    Error::Io {
        path: path.to_owned(),
        source,
    }
}
pub(crate) fn invalid(message: impl Into<String>) -> Error {
    Error::Invalid(message.into())
}
pub(crate) fn identifier(s: &str) -> bool {
    let mut chars = s.chars();
    matches!(chars.next(), Some(c) if c.is_ascii_alphabetic() || c == '_')
        && chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
}
pub(crate) fn definition(s: &str) -> bool {
    !s.is_empty() && s.split("::").all(identifier)
}
impl Manifest {
    pub fn parse(text: &str) -> Result<Self, Error> {
        Self::parse_host(text, None)
    }
    /// The validated stack size in bytes, or the 1 MiB default.
    pub fn stack_size(&self) -> u32 {
        self.build
            .stack_size
            .and_then(|size| u32::try_from(size).ok())
            .unwrap_or(DEFAULT_STACK_SIZE)
    }
    /// Whether the `alloc` layer is enabled (growable by default).
    pub fn alloc(&self) -> bool {
        self.build.alloc.unwrap_or(true)
    }
    /// Explicit fixed pool size, separate from stack and static data, or one
    /// page as the fallback for callers that do not perform CLI estimation.
    /// The CLI estimates known `List::with_capacity` requests when omitted.
    pub fn fixed_heap_pages(&self) -> u32 {
        self.build.fixed_heap_pages.unwrap_or(1)
    }
    pub fn validate(&self) -> Result<(), Error> {
        if let Some(host) = &self.host {
            host.validate()?;
        }
        if let Some(pages) = self.build.fixed_heap_pages {
            if self.alloc() {
                return Err(Error::Build(
                    "fixed_heap_pages requires allocator = \"fixed\"".into(),
                ));
            }
            if !(1..=65_534).contains(&pages) {
                return Err(Error::Build(
                    "fixed_heap_pages must be between 1 and 65534".into(),
                ));
            }
        }
        if let Some(size) = self.build.stack_size {
            let range = format!("{MIN_STACK_SIZE} to {MAX_STACK_SIZE}");
            if size <= 0 {
                return Err(Error::Build(format!(
                    "stack_size must be a positive number of bytes ({range}), got {size}"
                )));
            }
            if size < i64::from(MIN_STACK_SIZE) || size > i64::from(MAX_STACK_SIZE) {
                return Err(Error::Build(format!(
                    "stack_size {size} is outside the supported range of {range} bytes"
                )));
            }
            if size % i64::from(STACK_SIZE_ALIGNMENT) != 0 {
                return Err(Error::Build(format!(
                    "stack_size {size} must be a multiple of {STACK_SIZE_ALIGNMENT} bytes"
                )));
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
        use memobits_package_abi::artifact::valid_identity_atom;
        if !valid_identity_atom(&self.package.name)
            || self
                .package
                .version
                .as_deref()
                .is_some_and(|version| !valid_identity_atom(version))
        {
            return Err(invalid("package names and versions require ASCII letters, digits, '.', '_', '+' or '-' and cannot be '.' or '..'"));
        }
        if self.package.src.as_os_str().is_empty() {
            return Err(invalid("package.src must not be empty"));
        }
        if self.package.entry.as_ref().is_some_and(|v| !definition(v)) {
            return Err(invalid("host entry must be a definition path"));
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
            if dependency.memory == DependencyMemory::Internal
                && (dependency.external || dependency.kind == DependencyKind::Binary)
            {
                return Err(invalid(format!("dependency {name:?}: internal memory requires a source package with external = false")));
            }
            if dependency.src.trim().is_empty() {
                return Err(invalid(format!(
                    "dependency {name:?} requires nonempty type and path"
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
