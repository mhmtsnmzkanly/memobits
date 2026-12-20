use super::errors::{CliError, CliResult};
use memobits_project::{BinaryPackageArtifact, Project};
pub(super) use memobits_runner::{dependency_directory, load_external_dependencies};
use memobits_runner::{
    load_external_dependency_records, sha256_hex, ExternalDependencyManifest,
    ExternalDependencyRecord, EXTERNAL_MANIFEST_VERSION,
};
use std::{
    fmt::Display,
    fs::{self, OpenOptions},
    io::Write,
    path::{Path, PathBuf},
    sync::atomic::{AtomicU64, Ordering},
};

static NEXT_TEMP: AtomicU64 = AtomicU64::new(0);
fn default_output(project: &Project, suffix: &str) -> PathBuf {
    project
        .manifest_path
        .parent()
        .unwrap_or(Path::new("."))
        .join("target")
        .join(project.manifest.host_name().unwrap_or("cli"))
        .join(format!("{}{suffix}.wasm", project.manifest.package.name))
}

pub(super) fn default_build_output(project: &Project, library: bool, component: bool) -> PathBuf {
    let suffix = match (library, component) {
        (false, false) => "",
        (true, false) => ".lib",
        (false, true) => ".component",
        (true, true) => ".lib.component",
    };
    default_output(project, suffix)
}

pub(super) fn default_test_output(project: &Project) -> PathBuf {
    default_output(project, ".tests")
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
    let wit = path.with_extension("wit");
    if wit == path || path.with_extension("json") == path {
        return Err(CliError::export(
            "output collides with an artifact companion",
        ));
    }
    let document = super::publication::wit_document(wasm)?;
    let previous_wit = if wit.exists() || wit.is_symlink() {
        let old = if path.is_file() && !path.is_symlink() {
            read_bytes(path)?
        } else {
            Vec::new()
        };
        if wasmparser::Parser::is_component(&old) || document.is_some() {
            super::publication::generated_wit(path, &old)?
        } else {
            false
        }
    } else {
        false
    };
    let locator = super::publication::locator(path, wasm)?;
    super::publication::check_destination(path)?;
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

    for temp in [&root_temp, &sidecar_temp, &root_backup, &sidecar_backup] {
        if temp.exists() || temp.is_symlink() {
            return Err(CliError::TemporaryOutput);
        }
    }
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
    let wit_backup = root_backup.with_extension("wit.bak");
    let mut saved = false;
    let mut installed = false;
    let publish = (|| -> CliResult<()> {
        if previous_wit {
            if wit_backup.exists() || wit_backup.is_symlink() {
                return Err(CliError::TemporaryOutput);
            }
            fs::rename(&wit, &wit_backup).map_err(|e| CliError::file(wit.display(), e))?;
            saved = true;
        }
        if let Some(text) = document {
            write_atomically(&wit, &text)?;
            installed = true;
        }
        if let Some(json) = locator {
            write_atomically(&path.with_extension("json"), &json)?;
        }
        Ok(())
    })();
    if let Err(error) = publish {
        if installed {
            let _ = fs::remove_file(&wit);
        }
        if saved {
            restore_backup(&wit_backup, &wit, true);
        }
        let _ = fs::remove_file(path);
        if !dependencies.is_empty() {
            let _ = fs::remove_dir_all(&sidecar);
        }
        restore_backup(&root_backup, path, root_existed);
        restore_backup(&sidecar_backup, &sidecar, sidecar_existed);
        return Err(error);
    }
    if saved {
        let _ = fs::remove_file(&wit_backup);
    }
    let _ = fs::remove_file(&root_backup);
    let _ = fs::remove_dir_all(&sidecar_backup);
    Ok(())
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
        let loaded_dependencies = load_external_dependency_records(&canonical_path)?;
        if let Some(header) = memobits_package_abi::artifact::Header::read(&artifact.bytes)
            .map_err(|e| CliError::export(e.to_string()))?
        {
            super::publication::verify(&canonical_path, &artifact.bytes, &header)?;
            let bundled = memobits_package_abi::bundled_dependencies(&artifact.bytes)
                .map_err(|e| CliError::export(e.to_string()))?;
            super::publication::verify_linked(&header, &bundled, false)?;
            let external: Vec<_> = loaded_dependencies
                .iter()
                .map(|item| item.dependency.clone())
                .collect();
            super::publication::verify_linked(&header, &external, true)?;
        }
        for loaded in loaded_dependencies {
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
                // Flattened sidecar members have no independent locator.
                artifact_path: None,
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
                "fixed allocator cannot use binary dependency '{}' because package '{}' declares growable memory or contains memory.grow; rebuild that package with allocation growth disabled",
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

fn restore_backup(backup: &Path, destination: &Path, existed: bool) {
    if existed {
        let _ = fs::rename(backup, destination);
    }
}
