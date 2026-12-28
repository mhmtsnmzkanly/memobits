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
        dependency_memory: manifest
            .dependencies
            .iter()
            .map(|(alias, dep)| (alias.clone(), dep.resolved_memory()))
            .collect(),
    };
    header.append(wasm).map_err(metadata_error)
}

pub(super) use memobits_runner::{load, locator, verify, verify_linked};

/// Only replace generated companions tied to the previous artifact.
/// The explicitly selected Wasm output may already be a regular file.
/// Return whether the verified artifact is byte-identical and has no
/// dependency directory. Callers must still compare each generated companion.
pub(super) fn check_destination(path: &Path, candidate: &[u8]) -> CliResult<bool> {
    let sidecar = super::artifacts::dependency_directory(path);
    let json = path.with_extension("json");
    let present = |p: &Path| p.is_symlink() || p.exists();
    if present(path) && (!path.is_file() || path.is_symlink()) {
        return Err(CliError::export("Wasm destination must be a regular file"));
    }
    if !present(&json) && !present(&sidecar) {
        return Ok(false);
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
        if sidecar.is_symlink() || !sidecar.is_dir() {
            return Err(CliError::export("expected a regular dependency directory"));
        }
        let deps = super::artifacts::load_external_dependencies(path)?;
        if deps.is_empty() {
            return Err(CliError::export(
                "refusing to replace an unrelated dependency directory",
            ));
        }
        verify_linked(&header, &deps, true)?;
        let dir = fs::read_dir(&sidecar).map_err(|e| CliError::file(sidecar.display(), e))?;
        let mut count = 0;
        for entry in dir {
            let kind = entry
                .and_then(|entry| entry.file_type())
                .map_err(|e| CliError::file(sidecar.display(), e))?;
            if !kind.is_file() {
                return Err(CliError::export("expected regular dependency files"));
            }
            count += 1;
        }
        if count != deps.len() + 1 {
            return Err(CliError::export(
                "dependency directory contains unrelated files",
            ));
        }
        return Ok(false);
    }
    Ok(bytes == candidate)
}
/// Print the encoded world, including all referenced interface packages.
// Decoded anonymous type exports cannot be referenced by name in WIT.
// Give their records a shared definition and re-export the same names
// from the original interfaces. Only the printable view is changed.
fn name_row_types(resolve: &mut wit_parser::Resolve, world: wit_parser::WorldId) -> CliResult<()> {
    use wit_parser::{Type, TypeDefKind, TypeOwner, WorldItem, WorldKey};
    let has_rows = resolve.types.iter().any(|(_, ty)| {
        matches!(
            ty.kind, TypeDefKind::List(Type::Id(id))
            if matches!(resolve.types[id].kind, TypeDefKind::Record(_))
        )
    });
    if !has_rows {
        return Ok(());
    }
    let mut exports = Vec::new();
    for item in resolve.worlds[world].exports.values() {
        let WorldItem::Interface { id, .. } = item else {
            continue;
        };
        let iface = &resolve.interfaces[*id];
        if iface.name.is_none() && iface.functions.is_empty() {
            for (name, ty) in &iface.types {
                if matches!(resolve.types[*ty].kind, TypeDefKind::Record(_)) {
                    exports.push((*id, name.clone(), *ty));
                }
            }
        }
    }
    let Some((first, _, _)) = exports.first() else {
        return Ok(());
    };
    let package = resolve.worlds[world]
        .package
        .ok_or_else(|| CliError::export("missing row package"))?;
    let mut shared = resolve.interfaces[*first].clone();
    shared.name = Some("row-types".into());
    shared.package = Some(package);
    shared.types.clear();
    let owner = resolve.interfaces.alloc(shared);
    resolve.packages[package]
        .interfaces
        .insert("row-types".into(), owner);
    for (id, name, ty) in exports {
        if resolve.interfaces[owner]
            .types
            .insert(name.clone(), ty)
            .is_some()
        {
            return Err(CliError::export(format!(
                "conflicting WIT row name '{name}'"
            )));
        }
        resolve.types[ty].owner = TypeOwner::Interface(owner);
        let mut alias = resolve.types[ty].clone();
        alias.kind = TypeDefKind::Type(Type::Id(ty));
        alias.owner = TypeOwner::Interface(id);
        let export = resolve.types.alloc(alias.clone());
        resolve.interfaces[id].types.insert(name.clone(), export);
        alias.owner = TypeOwner::World(world);
        let import = resolve.types.alloc(alias);
        resolve.worlds[world]
            .imports
            .insert(WorldKey::Name(name), WorldItem::Type(import));
    }
    Ok(())
}

pub(super) fn wit_document(wasm: &[u8]) -> CliResult<Option<Vec<u8>>> {
    if !wasmparser::Parser::is_component(wasm) {
        return Ok(None);
    }
    let wit_component::DecodedWasm::Component(mut resolve, world) = wit_component::decode(wasm)
        .map_err(|e| CliError::export(format!("cannot decode Component world: {e:#}")))?
    else {
        return Err(CliError::export("expected executable Component"));
    };
    let root = resolve.worlds[world]
        .package
        .ok_or_else(|| CliError::export("missing world package"))?;
    name_row_types(&mut resolve, world)?;
    let nested = resolve
        .topological_packages()
        .into_iter()
        .filter(|id| *id != root)
        .collect::<Vec<_>>();
    let mut printer = wit_component::WitPrinter::default();
    printer
        .print(&resolve, root, &nested)
        .map_err(|e| CliError::export(e.to_string()))?;
    let document = format!(
        "// Generated by mb build.
{}",
        printer.output
    );
    Ok(Some(document.into_bytes()))
}

pub(super) fn generated_wit(path: &Path, wasm: &[u8]) -> CliResult<bool> {
    let wit = path.with_extension("wit");
    if wit.is_symlink() {
        return Err(CliError::export("refusing to replace a WIT symlink"));
    }
    if !wit.exists() {
        return Ok(false);
    }
    if !wit.is_file()
        || wit_document(wasm)?.as_deref() != Some(super::artifacts::read_bytes(&wit)?.as_slice())
    {
        return Err(CliError::export(
            "refusing to replace an unrelated WIT file",
        ));
    }
    Ok(true)
}
