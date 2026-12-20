//! Validate every custom import in the root and dependencies before any start function runs.
macro_rules! link_custom {
    ($linker:ident, $root:ident, $pending:ident, $host:ident, $err:path) => {{
        use memobits_host::custom::{valid_name, Kind, Signature, Value, MAX_PARAMS, MODULE};
        use memobits_host::inputs::Access;
        let mut signatures = std::collections::BTreeMap::new();
        for module in std::iter::once($root).chain($pending.iter().map(|(_, module)| module)) {
            for import in module.imports().filter(|i| i.module() == MODULE) {
                let name = import.name();
                let invalid = || RunError::UnsupportedImport {
                    module: MODULE.into(),
                    name: name.into(),
                };
                let ExternType::Func(ty) = import.ty() else {
                    return Err(invalid());
                };
                let signature = custom_signature(&ty).ok_or_else(invalid)?;
                if signature.params.len() > MAX_PARAMS {
                    return Err(invalid());
                }
                if let Some(previous) = signatures.insert(name.to_owned(), signature.clone()) {
                    if previous != signature {
                        return Err(invalid());
                    }
                    continue;
                }
                let granted = $host.custom.decision().ok_or_else(invalid)?;
                if name == "granted" {
                    if signature
                        != (Signature {
                            params: vec![],
                            result: Some(Kind::I32),
                        })
                    {
                        return Err(invalid());
                    }
                    $linker
                        .func_wrap(MODULE, name, move || i32::from(granted))
                        .map_err(|e| RunError::Instantiate(e.to_string()))?;
                    continue;
                }
                if !valid_name(name) {
                    return Err(invalid());
                }
                let function = match &$host.custom {
                    Access::Granted(registry) => Some(
                        registry
                            .get(name)
                            .filter(|f| f.signature() == &signature)
                            .ok_or_else(invalid)?
                            .clone(),
                    ),
                    Access::Denied => None,
                    Access::Absent => return Err(invalid()),
                };
                $linker
                    .func_new(MODULE, name, ty.clone(), move |_, args, results| {
                        let function = function
                            .as_ref()
                            .ok_or_else(|| $err("custom permission denied"))?;
                        let mut values = [Value::I32(0); MAX_PARAMS];
                        for (dest, arg) in values.iter_mut().zip(args) {
                            *dest = custom_argument(arg)
                                .ok_or_else(|| $err("invalid custom argument"))?;
                        }
                        if let Some(value) = function.call(&values[..args.len()]).map_err($err)? {
                            results[0] = custom_result(value);
                        }
                        Ok(())
                    })
                    .map_err(|e| RunError::Instantiate(e.to_string()))?;
            }
        }
    }};
}
