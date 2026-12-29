//! Artifact loading and startup policy shared by the compiler CLI and the standalone runner.
pub mod debug_file;
mod launch;
mod version;
pub use version::version_report;
pub mod platform;
pub use launch::Launch;
pub use memobits_host::custom::{Kind as Scalar, Registry, Value};
pub use memobits_host::http;
pub use memobits_host::wit;
pub use memobits_runtime::{RunOptions, RunValue};

#[derive(Clone, Copy)]
pub enum Engine {
    Auto,
    Interpreter,
    #[cfg(feature = "wasmtime")]
    Wasmtime,
}

pub type Executor = fn(
    &[u8],
    &str,
    &RunOptions,
    &memobits_runtime::Host,
) -> Result<RunValue, memobits_runtime::RunError>;

impl Engine {
    /// Read runner options only before the guest argument delimiter.
    pub fn take(args: &mut Vec<std::ffi::OsString>) -> LoadResult<Self> {
        let mut selection = None;
        while let Some(at) = args
            .iter()
            .take_while(|s| *s != "--")
            .position(|s| s == "--engine")
        {
            if selection.is_some() {
                return Err(LoadError::usage("--engine may only be specified once"));
            }
            let value = args.get(at + 1).and_then(|s| s.to_str());
            selection = Some(match value {
                Some("wasmi") => Self::Interpreter,
                #[cfg(feature = "wasmtime")]
                Some("wasmtime") => Self::Wasmtime,
                #[cfg(not(feature = "wasmtime"))]
                Some("wasmtime") => {
                    return Err(LoadError::usage("built without the wasmtime feature"))
                }
                _ => return Err(LoadError::usage("--engine requires wasmi or wasmtime")),
            });
            args.drain(at..at + 2);
        }
        Ok(selection.unwrap_or(Self::Auto))
    }

    pub fn select(self, bytes: &[u8]) -> LoadResult<Executor> {
        let component = bytes.starts_with(b"\0asm\x0d\0\x01\0");
        match (self, component) {
            (Self::Auto | Self::Interpreter, false) => Ok(memobits_runtime::run_with_host),
            #[cfg(feature = "wasmtime")]
            (Self::Interpreter, true) => Err(LoadError::usage(
                "Components require Wasmtime, remove --engine wasmi",
            )),
            #[cfg(feature = "wasmtime")]
            (Self::Auto, true) | (Self::Wasmtime, _) => Ok(memobits_runtime::exec_with_host),
            #[cfg(not(feature = "wasmtime"))]
            (Self::Auto | Self::Interpreter, true) => Err(LoadError::usage(
                "Components require Wasmtime, built without the wasmtime feature. Install the default runner or rebuild from source with mb build --core",
            )),
        }
    }
}

impl Launch {
    /// Validate the artifact and consume this launch so captured resources
    /// are released on success, a guest trap or any startup error.
    pub fn run(
        self,
        path: &Path,
        entry: &str,
        engine: Engine,
        options: &RunOptions,
    ) -> LoadResult<RunValue> {
        self.run_with_debug(path, entry, engine, options, None)
    }

    pub fn run_with_debug(
        self,
        path: &Path,
        entry: &str,
        engine: Engine,
        options: &RunOptions,
        debug: Option<&Path>,
    ) -> LoadResult<RunValue> {
        let (bytes, header) = load_with_debug(path, false, debug)?;
        let header =
            header.ok_or_else(|| LoadError::usage("a memobits.artifact header is required"))?;
        let execute = engine.select(&bytes)?;
        let host = self.resolve(&header.required, &header.optional)?;
        execute(&bytes, entry, options, &host).map_err(LoadError::runtime)
    }
}
use memobits_host::HostCapability;
use memobits_package_abi::artifact::{digest, Header, Kind, MAX_LOCATOR_BYTES};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::{
    fmt, fs,
    io::{self, Read},
    path::{Path, PathBuf},
};

pub type LoadResult<T> = Result<T, LoadError>;

#[derive(Debug)]
pub enum LoadError {
    Usage(String),
    File(String, io::Error),
    Export(String),
    Runtime(memobits_runtime::RunError),
}
impl LoadError {
    fn file(name: impl fmt::Display, error: io::Error) -> Self {
        Self::File(name.to_string(), error)
    }
    fn export(message: impl Into<String>) -> Self {
        Self::Export(message.into())
    }
    fn usage(message: impl Into<String>) -> Self {
        Self::Usage(message.into())
    }
    fn runtime(error: memobits_runtime::RunError) -> Self {
        Self::Runtime(error)
    }
}
impl fmt::Display for LoadError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::File(name, e) => write!(f, "{name}: {e}"),
            Self::Usage(s) | Self::Export(s) => f.write_str(s),
            Self::Runtime(e) => e.fmt(f),
        }
    }
}

pub fn resolve(
    required: &[String],
    optional: &[String],
    granted: bool,
) -> LoadResult<Vec<HostCapability>> {
    memobits_host::Grants::negotiate(1, required, optional, granted)
        .map(|snapshot| snapshot.imports().to_vec())
        .map_err(LoadError::usage)
}

pub fn display_run_value(value: memobits_runtime::RunValue) -> String {
    display_artifact_value(value, false)
}

/// Render only top-level integer carriers as unsigned when explicitly requested.
/// The artifact result does not in general identify the source integer type.
pub fn display_artifact_value(value: memobits_runtime::RunValue, unsigned: bool) -> String {
    use memobits_runtime::RunValue;
    match value {
        RunValue::Aggregate(value) => value.to_string(),
        RunValue::Outcome(outcome) => outcome.to_string(),
        RunValue::Option(Some(value)) => format!("Some({value})"),
        RunValue::Option(None) | RunValue::NestedOption(None) => "None".into(),
        RunValue::NestedOption(Some(None)) => "Some(None)".into(),
        RunValue::NestedOption(Some(Some(value))) => format!("Some(Some({value}))"),
        RunValue::DeepOption { some_depth, value } => {
            let inner = value.map_or_else(|| "None".to_owned(), |value| value.to_string());
            format!(
                "{}{}{}",
                "Some(".repeat(some_depth.into()),
                inner,
                ")".repeat(some_depth.into())
            )
        }
        RunValue::Unit => "Unit".into(),
        RunValue::String(value) => format!("String({value:?})"),
        RunValue::I32(value) if unsigned => format!("u32({})", value as u32),
        RunValue::I64(value) if unsigned => format!("u64({})", value as u64),
        RunValue::I32(value) => format!("i32({value})"),
        RunValue::I64(value) => format!("i64({value})"),
        RunValue::F32(value) => format!("f32({value:?})"),
        RunValue::F64(value) => format!("f64({value:?})"),
    }
}

pub const EXTERNAL_MANIFEST_VERSION: u16 = 1;

#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct ExternalDependencyManifest {
    pub format_version: u16,
    pub dependencies: Vec<ExternalDependencyRecord>,
}

#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct ExternalDependencyRecord {
    pub module: String,
    pub aliases: Vec<String>,
    pub package: memobits_package_abi::PackageIdentity,
    pub exports: Vec<String>,
    pub path: String,
    pub sha256: String,
}

pub fn load_external_dependencies(
    artifact_path: &Path,
) -> LoadResult<Vec<memobits_package_abi::BundledDependency>> {
    Ok(load_external_dependency_records(artifact_path)?
        .into_iter()
        .map(|loaded| loaded.dependency)
        .collect())
}

pub struct LoadedExternalDependency {
    pub dependency: memobits_package_abi::BundledDependency,
    pub aliases: Vec<String>,
    pub artifact_path: PathBuf,
}

pub fn load_external_dependency_records(
    artifact_path: &Path,
) -> LoadResult<Vec<LoadedExternalDependency>> {
    let sidecar = dependency_directory(artifact_path);
    match fs::symlink_metadata(&sidecar) {
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => {
            return Ok(Vec::new());
        }
        Err(error) => return Err(LoadError::file(sidecar.display(), error)),
        Ok(metadata) if !metadata.file_type().is_dir() => {
            return Err(LoadError::export(format!(
                "dependency sidecar '{}' is not a directory",
                sidecar.display()
            )));
        }
        Ok(_) => {}
    }
    let manifest_path = sidecar.join("manifest.json");
    let manifest_metadata = fs::symlink_metadata(&manifest_path)
        .map_err(|error| LoadError::file(manifest_path.display(), error))?;
    if !manifest_metadata.file_type().is_file() {
        return Err(LoadError::export(format!(
            "dependency manifest '{}' is not a regular file",
            manifest_path.display()
        )));
    }
    let manifest_bytes = fs::read(&manifest_path)
        .map_err(|error| LoadError::file(manifest_path.display(), error))?;
    let manifest: ExternalDependencyManifest = serde_json::from_slice(&manifest_bytes)
        .map_err(|error| LoadError::export(format!("invalid dependency manifest: {error}")))?;
    if manifest.format_version != EXTERNAL_MANIFEST_VERSION {
        return Err(LoadError::export(format!(
            "unsupported dependency manifest version {}",
            manifest.format_version
        )));
    }
    let mut dependencies = Vec::with_capacity(manifest.dependencies.len());
    let mut seen_modules = std::collections::BTreeSet::new();
    for record in manifest.dependencies {
        let relative = Path::new(&record.path);
        if relative.is_absolute()
            || relative.components().count() != 1
            || !matches!(
                relative.components().next(),
                Some(std::path::Component::Normal(_))
            )
        {
            return Err(LoadError::export(format!(
                "invalid dependency artifact path {:?}",
                record.path
            )));
        }
        if !seen_modules.insert(record.module.clone()) {
            return Err(LoadError::export(format!(
                "duplicate package dependency module '{}'",
                record.module
            )));
        }
        let mut aliases = record.aliases.clone();
        aliases.sort();
        if aliases.is_empty()
            || aliases != record.aliases
            || aliases.windows(2).any(|pair| pair[0] == pair[1])
        {
            return Err(LoadError::export(format!(
                "invalid aliases for dependency '{}'",
                record.module
            )));
        }
        let artifact_path = sidecar.join(relative);
        let artifact_metadata = fs::symlink_metadata(&artifact_path)
            .map_err(|error| LoadError::file(artifact_path.display(), error))?;
        if !artifact_metadata.file_type().is_file() {
            return Err(LoadError::export(format!(
                "dependency artifact '{}' is not a regular file",
                artifact_path.display()
            )));
        }
        let wasm = fs::read(&artifact_path)
            .map_err(|error| LoadError::file(artifact_path.display(), error))?;
        if sha256_hex(&wasm) != record.sha256 {
            return Err(LoadError::export(format!(
                "SHA-256 mismatch for package dependency '{}'",
                record.module
            )));
        }
        let interface = memobits_package_abi::PackageInterface::from_wasm(&wasm)
            .map_err(|error| LoadError::export(error.to_string()))?;
        interface
            .validate_wasm(&wasm)
            .map_err(|error| LoadError::export(error.to_string()))?;
        if interface.package != record.package {
            return Err(LoadError::export(format!(
                "package identity mismatch for dependency '{}'",
                record.module
            )));
        }
        let mut exports = record.exports.clone();
        exports.sort();
        if exports != record.exports
            || exports.windows(2).any(|pair| pair[0] == pair[1])
            || exports.iter().any(|alias| {
                !interface
                    .exports
                    .iter()
                    .any(|interface_export| interface_export.alias == *alias)
            })
        {
            return Err(LoadError::export(format!(
                "invalid selected exports for dependency '{}'",
                record.module
            )));
        }
        let expected_module = match &interface.package.version {
            Some(version) => format!("memobits:package:{}@{version}", interface.package.name),
            None => format!("memobits:package:{}", interface.package.name),
        };
        if record.module != expected_module {
            return Err(LoadError::export(format!(
                "package module name mismatch for dependency '{}'",
                record.module
            )));
        }
        dependencies.push(LoadedExternalDependency {
            dependency: memobits_package_abi::BundledDependency {
                module: record.module,
                exports,
                wasm,
            },
            aliases: record.aliases,
            artifact_path,
        });
    }
    dependencies.sort_by(|left, right| left.dependency.module.cmp(&right.dependency.module));
    for (index, dep) in dependencies.iter().enumerate() {
        if dep.artifact_path != sidecar.join(format!("dependency-{index:04}.wasm")) {
            return Err(LoadError::export(
                "dependency path does not match the artifact locator",
            ));
        }
    }
    Ok(dependencies)
}

pub fn dependency_directory(artifact_path: &Path) -> PathBuf {
    let mut name = artifact_path
        .file_name()
        .unwrap_or_else(|| std::ffi::OsStr::new("artifact"))
        .to_os_string();
    name.push(".dependencies");
    artifact_path.with_file_name(name)
}

pub fn sha256_hex(bytes: &[u8]) -> String {
    use std::fmt::Write as _;
    Sha256::digest(bytes)
        .iter()
        .fold(String::with_capacity(64), |mut output, byte| {
            let _ = write!(output, "{byte:02x}");
            output
        })
}

fn metadata_error(error: memobits_package_abi::Error) -> LoadError {
    LoadError::export(error.to_string())
}

fn filename(path: &Path) -> LoadResult<String> {
    let name = path
        .file_name()
        .ok_or_else(|| LoadError::export("missing output filename"))?;
    if let Some(text) = name.to_str().filter(|s| !s.starts_with("~hex-")) {
        return Ok(text.to_owned());
    }
    // Native non-UTF-8 output paths keep their original OS bytes.
    use std::fmt::Write;
    let mut text = String::from("~hex-");
    for byte in name.as_encoded_bytes() {
        write!(text, "{byte:02x}").unwrap();
    }
    Ok(text)
}

pub fn locator(path: &Path, wasm: &[u8]) -> LoadResult<Option<Vec<u8>>> {
    let Some(header) = Header::read(wasm).map_err(metadata_error)? else {
        return Ok(None);
    };
    if path
        .extension()
        .is_some_and(|ext| ext.eq_ignore_ascii_case("json"))
    {
        return Err(LoadError::usage(
            "Wasm output cannot also be its JSON locator",
        ));
    }
    header
        .locator_json(&filename(path)?, wasm)
        .map(Some)
        .map_err(metadata_error)
}

pub fn verify(path: &Path, wasm: &[u8], header: &Header) -> LoadResult<()> {
    let adjacent = path.with_extension("json");
    match fs::symlink_metadata(&adjacent) {
        Ok(metadata) if metadata.is_file() && metadata.len() <= MAX_LOCATOR_BYTES as u64 => {}
        Ok(_) => {
            return Err(LoadError::export(
                "expected a regular artifact locator of at most 16 MiB",
            ))
        }
        Err(error)
            if error.kind() == std::io::ErrorKind::NotFound
                && !header.dependencies.iter().any(|d| d.external) =>
        {
            return Ok(())
        }
        Err(error) => return Err(LoadError::file(adjacent.display(), error)),
    }
    let mut json = Vec::new();
    fs::File::open(&adjacent)
        .and_then(|file| {
            file.take(MAX_LOCATOR_BYTES as u64 + 1)
                .read_to_end(&mut json)
        })
        .map_err(|error| LoadError::file(adjacent.display(), error))?;
    header
        .check_locator(&filename(path)?, wasm, &json)
        .map_err(metadata_error)
}

pub fn verify_linked(
    header: &Header,
    linked: &[memobits_package_abi::BundledDependency],
    external: bool,
) -> LoadResult<()> {
    let mut expected: std::collections::BTreeMap<_, _> = header
        .dependencies
        .iter()
        .filter(|d| d.external == external)
        .map(|d| (format!("memobits:package:{}", d.key()), d))
        .collect();
    let flat: std::collections::BTreeMap<_, _> = header
        .dependencies
        .iter()
        .map(|dep| (format!("memobits:package:{}", dep.key()), dep.sha256))
        .collect();
    for dep in linked {
        let Some(record) = expected
            .remove(&dep.module)
            .filter(|d| d.sha256 == digest(&dep.wasm))
        else {
            return Err(LoadError::export(format!(
                "dependency identity or SHA-256 mismatch for '{}'",
                dep.module
            )));
        };
        if let Some(child) = Header::read(&dep.wasm).map_err(metadata_error)? {
            if child.kind != Kind::Library || child.package != record.package {
                return Err(LoadError::export(format!(
                    "dependency header identity mismatch for '{}'",
                    dep.module
                )));
            }
            if external {
                let bundled = memobits_package_abi::bundled_dependencies(&dep.wasm)
                    .map_err(metadata_error)?;
                verify_linked(&child, &bundled, false)?;
                for nested in child.dependencies.iter().filter(|d| d.external) {
                    let module = format!("memobits:package:{}", nested.key());
                    if flat.get(module.as_str()) != Some(&nested.sha256) {
                        return Err(LoadError::export(format!(
                            "missing or mismatched flattened dependency '{module}'"
                        )));
                    }
                }
            }
        }
    }
    if let Some((module, _)) = expected.first_key_value() {
        return Err(LoadError::export(format!("missing dependency '{module}'")));
    }
    Ok(())
}

pub fn load(path: &Path, tests: bool) -> LoadResult<(Vec<u8>, Option<Header>)> {
    load_with_debug(path, tests, None)
}

/// Validate the published artifact before adding any in-memory custom sections.
pub fn load_with_debug(
    path: &Path,
    tests: bool,
    debug: Option<&Path>,
) -> LoadResult<(Vec<u8>, Option<Header>)> {
    let mut wasm = fs::read(path).map_err(|e| LoadError::file(path.display(), e))?;
    let header = Header::read(&wasm)
        .map_err(|e| LoadError::runtime(memobits_runtime::RunError::Validate(e.to_string())))?;
    if let Some(h) = &header {
        if !matches!(h.host.as_str(), "cli" | "core")
            || (h.host == "core" && (!h.required.is_empty() || !h.optional.is_empty()))
        {
            return Err(LoadError::usage(
                "unsupported artifact host or capability request",
            ));
        }
        if tests != (h.kind == Kind::Tests) {
            return Err(LoadError::usage(
                "test artifacts require mb test and a matching artifact kind",
            ));
        }
        verify(path, &wasm, h)?;
    }
    if let Some(debug) = debug {
        wasm = debug_file::restore(&wasm, &debug_file::read(debug)?)?;
    }
    if wasm.starts_with(b"\0asm\x01\0\0\0") {
        let external = load_external_dependencies(path)?;
        if let Some(h) = &header {
            let bundled =
                memobits_package_abi::bundled_dependencies(&wasm).map_err(metadata_error)?;
            verify_linked(h, &bundled, false)?;
            verify_linked(h, &external, true)?;
        }
        for dep in external {
            wasm = memobits_package_abi::append_bundled_dependency(
                &wasm,
                &dep.module,
                &dep.exports,
                &dep.wasm,
            )
            .map_err(metadata_error)?;
        }
    } else if header.as_ref().is_some_and(|h| !h.dependencies.is_empty()) {
        return Err(LoadError::export(
            "components cannot carry linked package dependencies",
        ));
    }
    Ok((wasm, header))
}

/// Project a standalone application into the browser SDK's trusted descriptor.
/// The descriptor records requested capabilities, never host grants.
pub fn web_descriptor(path: &Path) -> LoadResult<String> {
    let (bytes, header) = load(path, false)?;
    let header = header.ok_or_else(|| LoadError::usage("missing Memobits header"))?;
    if !bytes.starts_with(b"\0asm\x01\0\0\0")
        || header.kind != Kind::Application
        || !header.dependencies.is_empty()
        || header.entry.as_deref() != Some("main::main")
    {
        return Err(LoadError::usage(
            "expected a standalone core Wasm application with main::main",
        ));
    }
    Ok(serde_json::json!({
        "sha256": sha256_hex(&bytes),
        "required": header.required,
        "optional": header.optional
    })
    .to_string())
}

/// Interpret a completed entry only when the caller requested process status.
pub fn guest_status(value: memobits_runtime::RunValue) -> LoadResult<u8> {
    use memobits_runtime::{EntryOutcome as Outcome, EntrySuccess as Success, RunValue};
    let code =
        match value {
            RunValue::Unit | RunValue::Outcome(Outcome::Ok(Success::Unit)) => 0,
            RunValue::I32(n) | RunValue::Outcome(Outcome::Ok(Success::I32(n))) => i64::from(n),
            RunValue::I64(n) | RunValue::Outcome(Outcome::Ok(Success::I64(n))) => n,
            RunValue::Outcome(Outcome::Ok(Success::U8(n))) => i64::from(n),
            RunValue::Outcome(Outcome::Ok(Success::U16(n))) => i64::from(n),
            RunValue::Outcome(Outcome::Ok(Success::U32(n))) => i64::from(n),
            RunValue::Outcome(Outcome::Ok(Success::U64(n))) => i64::try_from(n).unwrap_or(-1),
            RunValue::Outcome(Outcome::Ok(Success::I8(n))) => i64::from(n),
            RunValue::Outcome(Outcome::Ok(Success::I16(n))) => i64::from(n),
            RunValue::Outcome(Outcome::Err(error)) => {
                return Ok(u8::try_from(error.code)
                    .ok()
                    .filter(|n| *n != 0)
                    .unwrap_or(1))
            }
            _ => return Err(LoadError::usage(
                "--exit-code requires a unit or integer result, optionally wrapped in an outcome",
            )),
        };
    u8::try_from(code).map_err(|_| LoadError::usage("--exit-code expects a result in 0..=255"))
}
