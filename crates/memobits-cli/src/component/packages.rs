//! Static linking for Component-contained Core package instances.
use super::*;
use memobits_package_abi::artifact::Header;
use memobits_project::{BinaryPackageArtifact, Project};
use std::borrow::Cow;
use wasmparser::{Parser, Payload, TypeRef};

pub(super) fn instantiate(
    c: &mut ComponentBuilder,
    root: &[u8],
    project: &Project,
    dependencies: &[BinaryPackageArtifact],
) -> Result<u32, String> {
    let mut modules = BTreeMap::new();
    let mut work = dependencies
        .iter()
        .map(|dep| {
            (
                dep.wasm_module.clone(),
                dep.selected_exports.clone(),
                Cow::Borrowed(dep.bytes.as_slice()),
            )
        })
        .collect::<Vec<_>>();
    while let Some((name, exports, bytes)) = work.pop() {
        if let Some((previous, selected)) = modules.get_mut(&name) {
            if previous != &bytes {
                return Err(format!("conflicting package '{name}'"));
            }
            if selected != &exports {
                return Err(format!("conflicting export selections for '{name}'"));
            }
            continue;
        }
        let nested =
            memobits_package_abi::bundled_dependencies(&bytes).map_err(|e| e.to_string())?;
        if let Some(header) = Header::read(&bytes).map_err(|e| e.to_string())? {
            memobits_runner::verify_linked(&header, &nested, false).map_err(|e| e.to_string())?;
        }
        work.extend(
            nested
                .into_iter()
                .map(|dep| (dep.module, dep.exports, Cow::Owned(dep.wasm))),
        );
        modules.insert(name, (bytes, exports));
    }
    let mut interfaces = BTreeMap::new();
    for (name, (bytes, exports)) in &modules {
        let interface =
            memobits_package_abi::linked_interface(name, bytes).map_err(|e| e.to_string())?;

        for alias in exports {
            interface
                .exports
                .iter()
                .find(|e| e.alias == *alias)
                .ok_or_else(|| format!("missing package export '{alias}'"))?;
        }
        interfaces.insert(name.as_str(), interface);
    }
    let mut shared = hosts::Interfaces::default();
    let mut pending = BTreeMap::new();
    for (name, bytes) in modules
        .iter()
        .map(|(name, (bytes, _))| (name.as_str(), bytes.as_ref()))
        .chain([("", root)])
    {
        let mut needs = BTreeMap::new();
        let header = Header::read(bytes).map_err(|e| e.to_string())?;
        if let Some(h) = &header {
            for dep in h.dependencies.iter().filter(|d| d.external) {
                let key = format!("memobits:package:{}", dep.key());
                if !modules.get(&key).is_some_and(|(bytes, _)| {
                    memobits_package_abi::artifact::digest(bytes) == dep.sha256
                }) {
                    return Err(format!("missing or mismatched external package '{key}'"));
                }
            }
        }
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
                            if let Some(header) = &header {
                                if !header.dependencies.iter().any(|d| {
                                    format!("memobits:package:{}", d.key()) == import.module
                                }) {
                                    return Err(format!(
                                        "undeclared package import '{}'",
                                        import.module
                                    ));
                                }
                            }
                            let sig = interfaces
                                .get(import.module)
                                .filter(|_| {
                                    modules[import.module].1.iter().any(|e| e == import.name)
                                })
                                .and_then(|i| i.exports.iter().find(|e| e.alias == import.name))
                                .map(|e| &e.signature)
                                .ok_or_else(|| {
                                    format!(
                                        "unselected package import '{}.{}'",
                                        import.module, import.name
                                    )
                                })?;
                            if !matches!(import.ty, TypeRef::Func(_)) {
                                return Err(format!(
                                    "package import '{}.{}' must be a function",
                                    import.module, import.name
                                ));
                            }
                            needs
                                .entry(import.module)
                                .or_insert_with(BTreeMap::new)
                                .insert(import.name, sig);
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
                    && needs.keys().all(|dep| instances.contains_key(dep))
            })
            .map(|(&n, _)| n)
            .ok_or("cycle in Component package imports")?;
        let (bytes, needs) = pending.remove(key).unwrap();
        let mut args = Vec::new();
        let mut bridges = Vec::new();
        for (dep, imports) in needs {
            let callee = instances[dep];
            let mut exports = Vec::new();
            for (name, sig) in imports {
                let func = if sig.requires_memory_bridge() {
                    let (func, bridge) =
                        package_bridge::Bridge::prepare(c, callee, name, sig, &interfaces[dep])
                            .map_err(|e| format!("package import '{dep}.{name}': {e}"))?;
                    bridges.push(bridge);
                    func
                } else {
                    c.core_alias_export(None, callee, name, ExportKind::Func)
                };
                exports.push((name, ExportKind::Func, func));
            }
            args.push((
                dep,
                ModuleArg::Instance(c.core_instantiate_exports(None, exports)),
            ));
        }
        let instance = hosts::instantiate(&mut shared, c, bytes, args)?;
        for bridge in bridges {
            bridge.connect(c, instance);
        }
        instances.insert(key, instance);
    }
    Ok(instances[""])
}
