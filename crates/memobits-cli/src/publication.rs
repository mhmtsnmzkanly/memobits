//! Bind the final artifact bytes and the dependency graph to the same policy.
use super::errors::{CliError, CliResult};
use memobits_package_abi::{
    artifact::{digest, Allocator, Dependency, Header, Kind},
    PackageIdentity, PackageInterface,
};
use memobits_project::{BinaryPackageArtifact, Project};
use std::{fs, path::Path};

fn metadata_error(error: memobits_package_abi::Error) -> CliError {
    CliError::export(error.to_string())
}

pub(super) fn describe(
    project: &Project,
    kind: Kind,
    wasm: &[u8],
    linked: &[BinaryPackageArtifact],
) -> CliResult<Vec<u8>> {
    let manifest = &project.manifest;
    let mut dependencies = Vec::with_capacity(linked.len());
    for dep in linked {
        let interface = PackageInterface::from_wasm(&dep.bytes).map_err(metadata_error)?;
        dependencies.push(Dependency {
            package: interface.package,
            sha256: digest(&dep.bytes),
            external: dep.external,
        });
    }
    dependencies.sort_by_cached_key(Dependency::key);
    let permissions = manifest
        .host
        .as_ref()
        .map(|host| host.permissions.clone())
        .unwrap_or_default();
    let header = Header {
        package: PackageIdentity {
            name: manifest.package.name.clone(),
            version: manifest.package.version.clone(),
        },
        entry: if kind == Kind::Application {
            manifest.package.entry.clone()
        } else {
            None
        },
        kind,
        host: manifest.host_name().unwrap_or("cli").to_owned(),
        allocator: if manifest.alloc() {
            Allocator::Growable
        } else {
            Allocator::Fixed {
                pages: manifest.build.fixed_heap_pages,
            }
        },
        stack_size: manifest.stack_size(),
        required: permissions.required,
        optional: permissions.optional,
        dependencies,
    };
    header.append(wasm).map_err(metadata_error)
}

pub(super) use memobits_runner::{load, locator, verify, verify_linked};

/// Only replace generated companions tied to the previous artifact.
/// The explicitly selected Wasm output may already be a regular file.
pub(super) fn check_destination(path: &Path) -> CliResult<()> {
    let sidecar = super::artifacts::dependency_directory(path);
    let json = path.with_extension("json");
    let present = |p: &Path| p.is_symlink() || p.exists();
    if present(path) && (!path.is_file() || path.is_symlink()) {
        return Err(CliError::export("Wasm destination must be a regular file"));
    }
    if !present(&json) && !present(&sidecar) {
        return Ok(());
    }
    if !present(path) {
        return Err(CliError::export(
            "artifact companion already exists without a matching Wasm file",
        ));
    }
    let bytes = super::artifacts::read_bytes(path)?;
    let Some(header) = Header::read(&bytes).map_err(metadata_error)? else {
        return Err(CliError::export(
            "refusing to replace unrecognized artifact companions",
        ));
    };
    verify(path, &bytes, &header)?;
    if present(&sidecar) {
        let deps = super::artifacts::load_external_dependencies(path)?;
        if deps.is_empty() {
            return Err(CliError::export(
                "refusing to replace an unrelated dependency directory",
            ));
        }
        verify_linked(&header, &deps, true)?;
        let dir = fs::read_dir(&sidecar).map_err(|e| CliError::file(sidecar.display(), e))?;
        if dir.count() != deps.len() + 1 {
            return Err(CliError::export(
                "dependency directory contains unrelated files",
            ));
        }
    }
    Ok(())
}
