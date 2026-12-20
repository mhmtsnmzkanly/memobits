//! Static linking for Component-contained Core package instances.
use super::*;
use memobits_package_abi::artifact::Header;
use memobits_project::{BinaryPackageArtifact, Project};
use wasmparser::{Parser, Payload, TypeRef};

pub(super) fn instantiate(
    c: &mut ComponentBuilder,
    root: &[u8],
    project: &Project,
    dependencies: &[BinaryPackageArtifact],
) -> Result<u32, String> {
    let mut signatures = BTreeMap::new();
    for dep in dependencies {
        let interface = memobits_package_abi::linked_interface(&dep.wasm_module, &dep.bytes)
            .map_err(|e| e.to_string())?;
        let mut selected = BTreeMap::new();
        for name in &dep.selected_exports {
            let export = interface
                .exports
                .iter()
                .find(|e| e.alias == *name)
                .ok_or_else(|| format!("missing package export '{name}'"))?;
            let direct = !export.signature.requires_memory_bridge();
            selected.insert(name.as_str(), direct);
        }
        if signatures
            .insert(dep.wasm_module.as_str(), selected)
            .is_some()
        {
            return Err(format!("duplicate package '{}'", dep.wasm_module));
        }
    }
    let mut shared = hosts::Interfaces::default();
    let mut pending = BTreeMap::new();
    for (name, bytes) in dependencies
        .iter()
        .map(|d| (d.wasm_module.as_str(), d.bytes.as_slice()))
        .chain([("", root)])
    {
        let mut needs = std::collections::BTreeSet::new();
        let header = Header::read(bytes).map_err(|e| e.to_string())?;
        for section in Parser::new(0).parse_all(bytes) {
            match section.map_err(|e| e.to_string())? {
                Payload::StartSection { .. } if !name.is_empty() => {
                    return Err(format!(
                        "package '{name}' cannot run a start function during linking"
                    ))
                }
                Payload::ImportSection(imports) => {
                    for import in imports.into_imports() {
                        let import = import.map_err(|e| e.to_string())?;
                        if let Some(op) =
                            memobits_runner::wit::from_core(import.module, import.name)
                        {
                            shared
                                .operations
                                .entry(op.module)
                                .or_default()
                                .insert(op.name, op);
                        }
                        if import.module.starts_with("memobits:package:") {
                            let direct = signatures
                                .get(import.module)
                                .and_then(|m| m.get(import.name))
                                .ok_or_else(|| {
                                    format!(
                                        "unselected package import '{}.{}'",
                                        import.module, import.name
                                    )
                                })?;
                            if !matches!(import.ty, TypeRef::Func(_)) || !direct {
                                return Err(format!("package import '{}.{}' requires cross-memory transfer, use a source dependency or build --core",import.module,import.name));
                            }
                            needs.insert(import.module);
                        } else if !name.is_empty() {
                            let service = import
                                .module
                                .strip_prefix("memobits:")
                                .ok_or("unknown package import")?;
                            let allowed = header.as_ref().is_some_and(|h| {
                                h.host == "cli"
                                    && project.manifest.host.as_ref().is_some_and(|host| {
                                        (h.required.iter().any(|s| s == service)
                                            && host
                                                .permissions
                                                .required
                                                .iter()
                                                .any(|s| s == service))
                                            || (h.optional.iter().any(|s| s == service)
                                                && host.requests(service))
                                    })
                            });
                            if !allowed {
                                return Err(format!(
                                    "package '{name}' requires matching {service} permissions"
                                ));
                            }
                        }
                    }
                }
                _ => {}
            }
        }
        pending.insert(name, (bytes, needs));
    }
    let mut instances = BTreeMap::new();
    while !pending.is_empty() {
        let key = pending
            .iter()
            .find(|(name, (_, needs))| {
                (!name.is_empty() || pending.len() == 1)
                    && needs.iter().all(|dep| instances.contains_key(dep))
            })
            .map(|(&n, _)| n)
            .ok_or("cycle in Component package imports")?;
        let (bytes, needs) = pending.remove(key).unwrap();
        let args = needs
            .into_iter()
            .map(|dep| (dep, ModuleArg::Instance(instances[dep])))
            .collect();
        let instance = hosts::instantiate(&mut shared, c, bytes, args)?;
        instances.insert(key, instance);
    }
    Ok(instances[""])
}
