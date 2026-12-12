use super::errors::{CliError, CliResult};
use memobits_project::{BinaryPackageArtifact, Project};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::{
    fmt::Display,
    fs::{self, OpenOptions},
    io::Write,
    path::{Path, PathBuf},
    sync::atomic::{AtomicU64, Ordering},
};

static NEXT_TEMP: AtomicU64 = AtomicU64::new(0);
const EXTERNAL_MANIFEST_VERSION: u16 = 1;

#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub(super) struct ExternalDependencyManifest {
    pub format_version: u16,
    pub dependencies: Vec<ExternalDependencyRecord>,
}

#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub(super) struct ExternalDependencyRecord {
    pub module: String,
    pub aliases: Vec<String>,
    pub package: memobits_package_abi::PackageIdentity,
    pub exports: Vec<String>,
    pub path: String,
    pub sha256: String,
}

fn default_output(project: &Project, filename: &str) -> PathBuf {
    project
        .manifest_path
        .parent()
        .unwrap_or(Path::new("."))
        .join("target")
        .join("memobits")
        .join(filename)
}

pub(super) fn default_build_output(project: &Project, library: bool, component: bool) -> PathBuf {
    let filename = match (library, component) {
        (false, false) => "app.wasm",
        (true, false) => "library.wasm",
        (false, true) => "component.wasm",
        (true, true) => "library-component.wasm",
    };
    default_output(project, filename)
}

pub(super) fn default_test_output(project: &Project) -> PathBuf {
    default_output(project, "tests.wasm")
}

pub(super) fn read_bytes(path: impl AsRef<Path>) -> CliResult<Vec<u8>> {
    let path = path.as_ref();
    fs::read(path).map_err(|error| CliError::file(path.display(), error))
}

// The caller supplies the displayed name: fmt intentionally uses a different
// presentation of paths than the standalone source commands.
pub(super) fn read_text(path: &Path, name: impl Display) -> CliResult<String> {
    fs::read_to_string(path).map_err(|error| CliError::file(name, error))
}

pub(super) fn write_text(path: &Path, name: impl Display, text: &str) -> CliResult<()> {
    fs::write(path, text).map_err(|error| CliError::file(name, error))
}

pub(super) fn write_atomically(path: &Path, bytes: &[u8]) -> CliResult<()> {
    let parent = path
        .parent()
        .filter(|parent| !parent.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    fs::create_dir_all(parent).map_err(|error| CliError::file(parent.display(), error))?;
    let mut temp_path = None;
    let mut temp_file = None;
    for _ in 0..16 {
        let sequence = NEXT_TEMP.fetch_add(1, Ordering::Relaxed);
        let candidate = parent.join(format!(
            ".memobits-build-{}-{sequence}.tmp",
            std::process::id()
        ));
        match OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&candidate)
        {
            Ok(file) => {
                temp_path = Some(candidate);
                temp_file = Some(file);
                break;
            }
            Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(error) => return Err(CliError::file(candidate.display(), error)),
        }
    }
    let Some(temp_path) = temp_path else {
        return Err(CliError::TemporaryOutput);
    };
    let mut temp_file = temp_file.expect("temporary file path and handle are paired");
    if let Err(error) = temp_file
        .write_all(bytes)
        .and_then(|()| temp_file.sync_all())
    {
        let _ = fs::remove_file(&temp_path);
        return Err(CliError::file(temp_path.display(), error));
    }
    drop(temp_file);
    if let Err(error) = fs::rename(&temp_path, path) {
        let _ = fs::remove_file(&temp_path);
        return Err(CliError::file(path.display(), error));
    }
    Ok(())
}

pub(super) fn write_build_artifact_set_atomically(
    path: &Path,
    wasm: &[u8],
    dependencies: &[BinaryPackageArtifact],
) -> CliResult<()> {
    let parent = path
        .parent()
        .filter(|parent| !parent.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    fs::create_dir_all(parent).map_err(|error| CliError::file(parent.display(), error))?;
    let sidecar = dependency_directory(path);
    let sequence = NEXT_TEMP.fetch_add(1, Ordering::Relaxed);
    let stem = path
        .file_name()
        .unwrap_or_else(|| std::ffi::OsStr::new("artifact"))
        .to_string_lossy();
    let root_temp = parent.join(format!(
        ".{stem}.memobits-{}-{sequence}.tmp",
        std::process::id()
    ));
    let sidecar_temp = parent.join(format!(
        ".{stem}.dependencies-{}-{sequence}.tmp",
        std::process::id()
    ));
    let root_backup = parent.join(format!(
        ".{stem}.memobits-{}-{sequence}.bak",
        std::process::id()
    ));
    let sidecar_backup = parent.join(format!(
        ".{stem}.dependencies-{}-{sequence}.bak",
        std::process::id()
    ));

    let staged = (|| -> CliResult<()> {
        let mut file = OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&root_temp)
            .map_err(|error| CliError::file(root_temp.display(), error))?;
        file.write_all(wasm)
            .and_then(|()| file.sync_all())
            .map_err(|error| CliError::file(root_temp.display(), error))?;

        if !dependencies.is_empty() {
            fs::create_dir(&sidecar_temp)
                .map_err(|error| CliError::file(sidecar_temp.display(), error))?;
            let mut records = Vec::with_capacity(dependencies.len());
            for (index, dependency) in dependencies.iter().enumerate() {
                let interface =
                    memobits_package_abi::PackageInterface::from_wasm(&dependency.bytes)
                        .map_err(|error| CliError::export(error.to_string()))?;
                let filename = format!("dependency-{index:04}.wasm");
                let artifact_path = sidecar_temp.join(&filename);
                let mut artifact = OpenOptions::new()
                    .write(true)
                    .create_new(true)
                    .open(&artifact_path)
                    .map_err(|error| CliError::file(artifact_path.display(), error))?;
                artifact
                    .write_all(&dependency.bytes)
                    .and_then(|()| artifact.sync_all())
                    .map_err(|error| CliError::file(artifact_path.display(), error))?;
                records.push(ExternalDependencyRecord {
                    module: dependency.wasm_module.clone(),
                    aliases: dependency.aliases.clone(),
                    package: interface.package,
                    exports: dependency.selected_exports.clone(),
                    path: filename,
                    sha256: sha256_hex(&dependency.bytes),
                });
            }
            records.sort_by(|left, right| left.module.cmp(&right.module));
            let manifest = ExternalDependencyManifest {
                format_version: EXTERNAL_MANIFEST_VERSION,
                dependencies: records,
            };
            let manifest_path = sidecar_temp.join("manifest.json");
            let bytes = serde_json::to_vec_pretty(&manifest)
                .map_err(|error| CliError::export(error.to_string()))?;
            let mut file = OpenOptions::new()
                .write(true)
                .create_new(true)
                .open(&manifest_path)
                .map_err(|error| CliError::file(manifest_path.display(), error))?;
            file.write_all(&bytes)
                .and_then(|()| file.sync_all())
                .map_err(|error| CliError::file(manifest_path.display(), error))?;
            // Directory fsync is supported on Unix. Windows cannot open a
            // directory with File::open; individual staged files are synced
            // above on every platform before the rollback-aware rename.
            #[cfg(unix)]
            fs::File::open(&sidecar_temp)
                .and_then(|directory| directory.sync_all())
                .map_err(|error| CliError::file(sidecar_temp.display(), error))?;
        }
        Ok(())
    })();
    if let Err(error) = staged {
        let _ = fs::remove_file(&root_temp);
        let _ = fs::remove_dir_all(&sidecar_temp);
        return Err(error);
    }

    let root_existed = path.exists();
    let sidecar_existed = sidecar.exists();
    if root_existed {
        fs::rename(path, &root_backup).map_err(|error| {
            let _ = fs::remove_file(&root_temp);
            let _ = fs::remove_dir_all(&sidecar_temp);
            CliError::file(path.display(), error)
        })?;
    }
    if sidecar_existed {
        if let Err(error) = fs::rename(&sidecar, &sidecar_backup) {
            if root_existed {
                let _ = fs::rename(&root_backup, path);
            }
            let _ = fs::remove_file(&root_temp);
            let _ = fs::remove_dir_all(&sidecar_temp);
            return Err(CliError::file(sidecar.display(), error));
        }
    }
    if let Err(error) = fs::rename(&root_temp, path) {
        restore_backup(&root_backup, path, root_existed);
        restore_backup(&sidecar_backup, &sidecar, sidecar_existed);
        let _ = fs::remove_file(&root_temp);
        let _ = fs::remove_dir_all(&sidecar_temp);
        return Err(CliError::file(path.display(), error));
    }
    if !dependencies.is_empty() {
        if let Err(error) = fs::rename(&sidecar_temp, &sidecar) {
            let _ = fs::remove_file(path);
            restore_backup(&root_backup, path, root_existed);
            restore_backup(&sidecar_backup, &sidecar, sidecar_existed);
            let _ = fs::remove_dir_all(&sidecar_temp);
            return Err(CliError::file(sidecar.display(), error));
        }
    }
    let _ = fs::remove_file(&root_backup);
    let _ = fs::remove_dir_all(&sidecar_backup);
    Ok(())
}

pub(super) fn load_external_dependencies(
    artifact_path: &Path,
) -> CliResult<Vec<memobits_package_abi::BundledDependency>> {
    Ok(load_external_dependency_records(artifact_path)?
        .into_iter()
        .map(|loaded| loaded.dependency)
        .collect())
}

struct LoadedExternalDependency {
    dependency: memobits_package_abi::BundledDependency,
    aliases: Vec<String>,
    artifact_path: PathBuf,
}

fn load_external_dependency_records(
    artifact_path: &Path,
) -> CliResult<Vec<LoadedExternalDependency>> {
    let sidecar = dependency_directory(artifact_path);
    match fs::symlink_metadata(&sidecar) {
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => {
            return Ok(Vec::new());
        }
        Err(error) => return Err(CliError::file(sidecar.display(), error)),
        Ok(metadata) if !metadata.file_type().is_dir() => {
            return Err(CliError::export(format!(
                "dependency sidecar '{}' is not a directory",
                sidecar.display()
            )));
        }
        Ok(_) => {}
    }
    let manifest_path = sidecar.join("manifest.json");
    let manifest_metadata = fs::symlink_metadata(&manifest_path)
        .map_err(|error| CliError::file(manifest_path.display(), error))?;
    if !manifest_metadata.file_type().is_file() {
        return Err(CliError::export(format!(
            "dependency manifest '{}' is not a regular file",
            manifest_path.display()
        )));
    }
    let manifest_bytes =
        fs::read(&manifest_path).map_err(|error| CliError::file(manifest_path.display(), error))?;
    let manifest: ExternalDependencyManifest = serde_json::from_slice(&manifest_bytes)
        .map_err(|error| CliError::export(format!("invalid dependency manifest: {error}")))?;
    if manifest.format_version != EXTERNAL_MANIFEST_VERSION {
        return Err(CliError::export(format!(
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
            return Err(CliError::export(format!(
                "invalid dependency artifact path {:?}",
                record.path
            )));
        }
        if !seen_modules.insert(record.module.clone()) {
            return Err(CliError::export(format!(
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
            return Err(CliError::export(format!(
                "invalid aliases for dependency '{}'",
                record.module
            )));
        }
        let artifact_path = sidecar.join(relative);
        let artifact_metadata = fs::symlink_metadata(&artifact_path)
            .map_err(|error| CliError::file(artifact_path.display(), error))?;
        if !artifact_metadata.file_type().is_file() {
            return Err(CliError::export(format!(
                "dependency artifact '{}' is not a regular file",
                artifact_path.display()
            )));
        }
        let wasm = fs::read(&artifact_path)
            .map_err(|error| CliError::file(artifact_path.display(), error))?;
        if sha256_hex(&wasm) != record.sha256 {
            return Err(CliError::export(format!(
                "SHA-256 mismatch for package dependency '{}'",
                record.module
            )));
        }
        let interface = memobits_package_abi::PackageInterface::from_wasm(&wasm)
            .map_err(|error| CliError::export(error.to_string()))?;
        interface
            .validate_wasm(&wasm)
            .map_err(|error| CliError::export(error.to_string()))?;
        if interface.package != record.package {
            return Err(CliError::export(format!(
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
            return Err(CliError::export(format!(
                "invalid selected exports for dependency '{}'",
                record.module
            )));
        }
        let expected_module = match &interface.package.version {
            Some(version) => format!("memobits:package:{}@{version}", interface.package.name),
            None => format!("memobits:package:{}", interface.package.name),
        };
        if record.module != expected_module {
            return Err(CliError::export(format!(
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
    Ok(dependencies)
}

/// Add each package artifact's external sidecar dependencies to the build
/// graph. This flattens external dependency closures so a built artifact can
/// be moved together with its own single sidecar directory.
pub(super) fn include_external_dependency_closures(
    artifacts: &mut Vec<BinaryPackageArtifact>,
) -> CliResult<()> {
    let mut expanded_paths = std::collections::BTreeSet::new();
    let mut index = 0;
    while index < artifacts.len() {
        let artifact = &artifacts[index];
        let path = artifact.artifact_path.clone();
        index += 1;
        let Some(path) = path else {
            continue;
        };
        let canonical_path =
            fs::canonicalize(&path).map_err(|error| CliError::file(path.display(), error))?;
        if !expanded_paths.insert(canonical_path.clone()) {
            continue;
        }
        for loaded in load_external_dependency_records(&canonical_path)? {
            let dependency = loaded.dependency;
            if let Some(existing) = artifacts
                .iter_mut()
                .find(|existing| existing.wasm_module == dependency.module)
            {
                if existing.bytes != dependency.wasm {
                    return Err(CliError::export(format!(
                        "package identity '{}' resolves to multiple artifacts",
                        dependency.module
                    )));
                }
                existing.aliases.extend(loaded.aliases);
                existing.aliases.sort();
                existing.aliases.dedup();
                existing.selected_exports.extend(dependency.exports);
                existing.selected_exports.sort();
                existing.selected_exports.dedup();
                continue;
            }
            artifacts.push(BinaryPackageArtifact {
                dependency_alias: loaded
                    .aliases
                    .first()
                    .cloned()
                    .unwrap_or_else(|| dependency.module.clone()),
                aliases: loaded.aliases,
                wasm_module: dependency.module,
                selected_exports: dependency.exports,
                external: true,
                bytes: dependency.wasm,
                artifact_path: Some(loaded.artifact_path),
            });
        }
    }
    artifacts.sort_by(|left, right| left.wasm_module.cmp(&right.wasm_module));
    Ok(())
}

/// Ensure a fixed-memory project does not link a binary package that can grow
/// its own memory. Inspect embedded dependencies recursively as package
/// artifacts may carry bundled modules in custom sections.
pub(super) fn validate_fixed_dependencies(
    fixed_memory: bool,
    artifacts: &[BinaryPackageArtifact],
) -> CliResult<()> {
    if !fixed_memory {
        return Ok(());
    }
    for artifact in artifacts {
        if let Some(module) = find_growable_package(&artifact.wasm_module, &artifact.bytes)? {
            return Err(CliError::export(format!(
                "build.alloc = false cannot use binary dependency '{}' because package '{}' declares growable memory or contains memory.grow; rebuild that package with allocation growth disabled",
                artifact.dependency_alias, module
            )));
        }
    }
    Ok(())
}

fn find_growable_package(module: &str, wasm: &[u8]) -> CliResult<Option<String>> {
    use std::borrow::Cow;

    let mut pending = vec![(module.to_owned(), Cow::Borrowed(wasm))];
    while let Some((module, wasm)) = pending.pop() {
        if module_can_grow(wasm.as_ref())? {
            return Ok(Some(module));
        }
        let bundled = memobits_package_abi::bundled_dependencies(wasm.as_ref())
            .map_err(|error| CliError::export(error.to_string()))?;
        pending.extend(
            bundled
                .into_iter()
                .map(|dependency| (dependency.module, Cow::Owned(dependency.wasm))),
        );
    }
    Ok(None)
}

fn module_can_grow(wasm: &[u8]) -> CliResult<bool> {
    let mut can_grow = false;
    for payload in wasmparser::Parser::new(0).parse_all(wasm) {
        match payload.map_err(|error| CliError::export(error.to_string()))? {
            wasmparser::Payload::ImportSection(imports) => {
                for import in imports.into_imports() {
                    if let wasmparser::TypeRef::Memory(memory) = import
                        .map_err(|error| CliError::export(error.to_string()))?
                        .ty
                    {
                        can_grow |= memory.maximum != Some(memory.initial);
                    }
                }
            }
            wasmparser::Payload::MemorySection(memories) => {
                for memory in memories {
                    let memory = memory.map_err(|error| CliError::export(error.to_string()))?;
                    can_grow |= memory.maximum != Some(memory.initial);
                }
            }
            wasmparser::Payload::CodeSectionEntry(body) => {
                let mut operators = body
                    .get_operators_reader()
                    .map_err(|error| CliError::export(error.to_string()))?;
                while !operators.eof() {
                    let operator = operators
                        .read()
                        .map_err(|error| CliError::export(error.to_string()))?;
                    can_grow |= matches!(operator, wasmparser::Operator::MemoryGrow { .. });
                }
            }
            _ => {}
        }
    }
    Ok(can_grow)
}

fn dependency_directory(artifact_path: &Path) -> PathBuf {
    let mut name = artifact_path
        .file_name()
        .unwrap_or_else(|| std::ffi::OsStr::new("artifact"))
        .to_os_string();
    name.push(".dependencies");
    artifact_path.with_file_name(name)
}

fn sha256_hex(bytes: &[u8]) -> String {
    use std::fmt::Write as _;
    Sha256::digest(bytes)
        .iter()
        .fold(String::with_capacity(64), |mut output, byte| {
            let _ = write!(output, "{byte:02x}");
            output
        })
}

fn restore_backup(backup: &Path, destination: &Path, existed: bool) {
    if existed {
        let _ = fs::rename(backup, destination);
    }
}
