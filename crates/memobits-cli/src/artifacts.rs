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

pub(super) fn debug_path(path: &Path) -> PathBuf {
    let mut name = path.as_os_str().to_owned();
    name.push(".debug");
    name.into()
}

fn previous_debug(path: &Path, required: bool) -> CliResult<Option<Vec<u8>>> {
    let debug = debug_path(path);
    match fs::symlink_metadata(&debug) {
        Err(e) if e.kind() == std::io::ErrorKind::NotFound || !required => return Ok(None),
        Err(e) => return Err(CliError::file(debug.display(), e)),
        Ok(meta) if !meta.is_file() && !required => return Ok(None),
        Ok(_) => {}
    }
    let checked = || -> CliResult<Vec<u8>> {
        if !path.is_file() || path.is_symlink() {
            return Err(CliError::export("debug file has no matching Wasm artifact"));
        }
        let bytes = memobits_runner::debug_file::read(&debug)?;
        memobits_runner::debug_file::verify(&read_bytes(path)?, &bytes)?;
        Ok(bytes)
    };
    match checked() {
        Ok(bytes) => Ok(Some(bytes)),
        Err(e) if required => Err(e),
        Err(_) => Ok(None), // Leave unrelated neighbors alone.
    }
}

/// Split after cache lookup and final wrapping, so an exact cache hit and
/// a fresh build use the same table and the digest covers the public file.
pub(super) fn publish_build(
    path: &Path,
    wasm: &[u8],
    dependencies: &[BinaryPackageArtifact],
    split_debug: bool,
) -> CliResult<usize> {
    memobits_diagnostics::compiler_phase!(Publish);
    if split_debug {
        let (stripped, locations) = memobits_runner::debug_file::split(wasm)?;
        write_set(path, &stripped, dependencies, Some(&locations))?;
        Ok(stripped.len())
    } else {
        write_build_artifact_set_atomically(path, wasm, dependencies)?;
        Ok(wasm.len())
    }
}

pub(super) fn write_build_artifact_set_atomically(
    path: &Path,
    wasm: &[u8],
    dependencies: &[BinaryPackageArtifact],
) -> CliResult<()> {
    write_set(path, wasm, dependencies, None)
}

fn write_set(
    path: &Path,
    wasm: &[u8],
    dependencies: &[BinaryPackageArtifact],
    debug: Option<&[u8]>,
) -> CliResult<()> {
    let parent = path
        .parent()
        .filter(|parent| !parent.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    fs::create_dir_all(parent).map_err(|error| CliError::file(parent.display(), error))?;
    let wit = path.with_extension("wit");
    if path
        .extension()
        .is_some_and(|ext| ext.eq_ignore_ascii_case("wit") || ext.eq_ignore_ascii_case("json"))
    {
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
    let same = super::publication::check_destination(path, wasm)?;
    let previous = previous_debug(path, debug.is_some())?;
    // Destination ownership, symlinks and the old locator have been checked.
    // With identical Wasm, generated_wit compared against the same world.
    // A missing or noncanonical file must still be restored by publication.
    if same
        && previous.as_deref() == debug
        && !dependencies.iter().any(|d| d.external)
        && previous_wit == document.is_some()
        && locator.as_ref().is_some_and(|expected| {
            fs::read(path.with_extension("json")).is_ok_and(|actual| actual == *expected)
        })
    {
        return Ok(());
    }
    let sidecar = dependency_directory(path);
    let sequence = NEXT_TEMP.fetch_add(1, Ordering::Relaxed);
    let scratch = parent.join(format!(".memobits-{}-{sequence}.tmp", std::process::id()));
    let root_temp = scratch.join("root");
    let sidecar_temp = scratch.join("dependencies");
    let wit_temp = scratch.join("world");
    let json_temp = scratch.join("locator");
    let debug_temp = scratch.join("locations");
    let mut outputs = vec![
        (path.to_owned(), root_temp.clone()),
        (sidecar, sidecar_temp.clone()),
    ];
    if previous_wit || document.is_some() {
        outputs.push((wit.clone(), wit_temp.clone()));
    }
    if debug.is_some() || previous.is_some() {
        outputs.push((debug_path(path), debug_temp.clone()));
    }
    outputs.push((path.with_extension("json"), json_temp.clone()));

    publish_set(
        &scratch,
        &outputs,
        || {
            stage_file(&root_temp, wasm)?;
            if let Some(data) = debug {
                stage_file(&debug_temp, data)?;
            }
            // Bundled dependencies are already in the artifact. Stage external
            // files in link order directly from the loaded dependency graph.
            let mut external = dependencies.iter().filter(|d| d.external).peekable();
            if external.peek().is_some() {
                fs::create_dir(&sidecar_temp)
                    .map_err(|error| CliError::file(sidecar_temp.display(), error))?;
                let mut records = Vec::new();
                for (index, dependency) in external.enumerate() {
                    let interface =
                        memobits_package_abi::PackageInterface::from_wasm(&dependency.bytes)
                            .map_err(|error| CliError::export(error.to_string()))?;
                    let filename = format!("dependency-{index:04}.wasm");
                    let artifact_path = sidecar_temp.join(&filename);
                    stage_file(&artifact_path, &dependency.bytes)?;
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
                stage_file(&manifest_path, &bytes)?;
                // Directory fsync is supported on Unix. Windows cannot open a
                // directory with File::open; individual staged files are synced
                // above on every platform before the rollback-aware rename.
                #[cfg(unix)]
                fs::File::open(&sidecar_temp)
                    .and_then(|directory| directory.sync_all())
                    .map_err(|error| CliError::file(sidecar_temp.display(), error))?;
            }
            if document.is_some() && !previous_wit && (wit.exists() || wit.is_symlink()) {
                return Err(CliError::export("unexpected WIT file while staging"));
            }
            if let Some(text) = document {
                stage_file(&wit_temp, &text)?;
            }
            if let Some(json) = locator {
                stage_file(&json_temp, &json)?;
            }
            // Revalidate ownership after potentially expensive dependency writes.
            super::publication::check_destination(path, wasm)?;
            if (debug.is_some() || previous.is_some()) && previous_debug(path, true)? != previous {
                return Err(CliError::export("debug companion changed while staging"));
            }
            if previous_wit && !super::publication::generated_wit(path, &read_bytes(path)?)? {
                return Err(CliError::export("generated WIT disappeared while staging"));
            }
            Ok(())
        },
        |from, to| fs::rename(from, to),
    )
}

fn stage_file(path: &Path, bytes: &[u8]) -> CliResult<()> {
    OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(path)
        .and_then(|mut file| {
            file.write_all(bytes)?;
            file.sync_all()
        })
        .map_err(|error| CliError::file(path.display(), error))
}

// Restore completed renames in reverse order on ordinary I/O errors. Multiple
// renames do not provide atomic visibility to readers or crash recovery.
// Callers must have exclusive write access. The second check detects changes
// during staging but cannot lock out writers between validation and rename.
fn publish_set(
    scratch: &Path,
    outputs: &[(PathBuf, PathBuf)],
    stage: impl FnOnce() -> CliResult<()>,
    mut rename: impl FnMut(&Path, &Path) -> std::io::Result<()>,
) -> CliResult<()> {
    let snapshot = || -> CliResult<Vec<_>> {
        outputs
            .iter()
            .map(|(dest, _)| match fs::symlink_metadata(dest) {
                Ok(meta) => Ok(Some((meta.file_type(), meta.len(), meta.modified().ok()))),
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(None),
                Err(e) => Err(CliError::file(dest.display(), e)),
            })
            .collect()
    };
    let before = snapshot()?;
    fs::create_dir(scratch).map_err(|e| CliError::file(scratch.display(), e))?;
    let mut journal = Vec::new();
    let result = (|| -> CliResult<()> {
        stage()?;
        if snapshot()? != before {
            return Err(CliError::export(
                "artifact destination changed while staging",
            ));
        }
        let mut move_path = |from: &Path, to: &Path| -> CliResult<()> {
            rename(from, to).map_err(|e| {
                CliError::file(format!("{} to {}", from.display(), to.display()), e)
            })?;
            journal.push((from.to_owned(), to.to_owned()));
            Ok(())
        };
        for (i, (dest, _)) in outputs.iter().enumerate() {
            if dest
                .try_exists()
                .map_err(|e| CliError::file(dest.display(), e))?
            {
                move_path(dest, &scratch.join(format!("{i}.bak")))?;
            }
        }
        for (dest, staged) in outputs {
            // No replacement means an obsolete generated companion.
            if staged
                .try_exists()
                .map_err(|e| CliError::file(staged.display(), e))?
            {
                move_path(staged, dest)?;
            }
        }
        Ok(())
    })();
    if let Err(error) = &result {
        let mut failures = Vec::new();
        for (original, moved) in journal.into_iter().rev() {
            if let Err(e) = rename(&moved, &original) {
                failures.push(format!(
                    "{} to {}: {e}",
                    moved.display(),
                    original.display()
                ));
            }
        }
        if !failures.is_empty() {
            return Err(CliError::export(format!(
                "{error}. Restoration failed (recovery directory {}): {}",
                scratch.display(),
                failures.join(", ")
            )));
        }
    }
    if let Err(e) = fs::remove_dir_all(scratch) {
        let outcome = match result {
            Ok(()) => "Artifacts published".to_owned(),
            Err(error) => error.to_string(),
        };
        return Err(CliError::export(format!(
            "{outcome}. Cannot clean up {}: {e}",
            scratch.display()
        )));
    }
    result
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

#[cfg(test)]
mod publication_tests;
