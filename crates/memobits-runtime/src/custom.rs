//! Validate every custom import in the root and dependencies before any start function runs.
pub(super) fn custom_i32_call(
    function: Option<&memobits_host::custom::Function>,
    args: &[memobits_host::custom::Value],
) -> Result<i32, String> {
    use memobits_host::custom::Value;
    let function = function.ok_or("custom permission denied")?;
    match function.call(args)? {
        Some(Value::I32(value)) => Ok(value),
        _ => Err("custom result type mismatch".into()),
    }
}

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
                match (signature.params.as_slice(), signature.result) {
                    ([], Some(Kind::I32)) => {
                        $linker
                            .func_wrap(MODULE, name, move || {
                                $crate::custom::custom_i32_call(function.as_ref(), &[])
                                    .map_err($err)
                            })
                            .map_err(|e| RunError::Instantiate(e.to_string()))?;
                        continue;
                    }
                    ([Kind::I32], Some(Kind::I32)) => {
                        $linker
                            .func_wrap(MODULE, name, move |arg: i32| {
                                $crate::custom::custom_i32_call(
                                    function.as_ref(),
                                    &[Value::I32(arg)],
                                )
                                .map_err($err)
                            })
                            .map_err(|e| RunError::Instantiate(e.to_string()))?;
                        continue;
                    }
                    _ => {}
                }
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

#[cfg(test)]
mod tests {
    use super::custom_i32_call;
    use memobits_host::custom::{Kind, Registry, Value};

    #[test]
    fn typed_calls_preserve_permission_signature_and_panic_errors() {
        let mut registry = Registry::default();
        registry
            .register("zero", &[], Some(Kind::I32), |_| Ok(Some(Value::I32(42))))
            .unwrap();
        registry
            .register("echo", &[Kind::I32], Some(Kind::I32), |args| {
                Ok(Some(args[0]))
            })
            .unwrap();
        registry
            .register("bad", &[], Some(Kind::I32), |_| Ok(Some(Value::I64(1))))
            .unwrap();
        registry
            .register("panic_call", &[], Some(Kind::I32), |_| panic!("callback"))
            .unwrap();
        assert_eq!(custom_i32_call(registry.get("zero"), &[]), Ok(42));
        assert_eq!(
            custom_i32_call(registry.get("echo"), &[Value::I32(-7)]),
            Ok(-7)
        );
        assert!(custom_i32_call(None, &[]).is_err());
        assert!(custom_i32_call(registry.get("echo"), &[]).is_err());
        assert!(custom_i32_call(registry.get("bad"), &[]).is_err());
        assert!(custom_i32_call(registry.get("panic_call"), &[]).is_err());
    }
}
