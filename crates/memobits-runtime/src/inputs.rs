//! The two engines share a single physical ABI for startup inputs.
macro_rules! link_inputs {
    ($linker:ident, $host:ident, $err:path, $($mutable:tt)?) => {{
        use memobits_host::inputs::{copy, length, ARGS, ENV};
        let bind_error = RunError::Instantiate;
        for (module, decision) in [
            (ARGS, $host.inputs.args.decision()),
            (ENV, $host.inputs.env.decision()),
        ] {
            let Some(granted) = decision else { continue };
            $linker
                .func_wrap(module, "granted", move || i32::from(granted))
                .map_err(|e| bind_error(e.to_string()))?;
            let source = $host.inputs.clone();
            let snapshot = $host.inputs.clone();
            if module == ARGS {
                let counts = snapshot.clone();
                $linker
                    .func_wrap(module, "count", move || counts.count().map_err($err))
                    .map_err(|e| bind_error(e.to_string()))?;
                $linker
                    .func_wrap(module, "get_len", move |index: i32| {
                        snapshot
                            .argument(index)
                            .and_then(length)
                            .map_err($err)
                    })
                    .map_err(|e| bind_error(e.to_string()))?;
            } else {
                $linker
                    .func_wrap(
                        module,
                        "get_len",
                        move |$($mutable)? caller: Caller<'_, ()>, ptr: i32, len: i32| {
                            if !granted {
                                return Err($err("process input permission denied"));
                            }
                            let memory = caller
                                .get_export(entry_abi::MEMORY_EXPORT)
                                .and_then(|e| e.into_memory())
                                .ok_or_else(|| {
                                    $err("environment lookup requires guest memory")
                                })?;
                            snapshot
                                .variable(memory.data(&caller), ptr, len)
                                .and_then(length)
                                .map_err($err)
                        },
                    )
                    .map_err(|e| bind_error(e.to_string()))?;
            }
            if module == ARGS {
                $linker
                    .func_wrap(
                        module,
                        "get_copy",
                        move |mut caller: Caller<'_, ()>, index: i32, ptr: i32, len: i32| {
                            if !granted {
                                return Err($err("process input permission denied"));
                            }
                            let memory = caller
                                .get_export(entry_abi::MEMORY_EXPORT)
                                .and_then(|e| e.into_memory())
                                .ok_or_else(|| $err("input copy requires guest memory"))?;
                            let value = source.argument(index).map_err($err)?;
                            copy(value, memory.data_mut(&mut caller), ptr, len).map_err($err)
                        },
                    )
                    .map_err(|e| bind_error(e.to_string()))?;
            } else {
                $linker
                    .func_wrap(
                        module,
                        "get_copy",
                        move |mut caller: Caller<'_, ()>, key: i32, size: i32, ptr: i32, len: i32| {
                            if !granted {
                                return Err($err("process input permission denied"));
                            }
                            let memory = caller
                                .get_export(entry_abi::MEMORY_EXPORT)
                                .and_then(|e| e.into_memory())
                                .ok_or_else(|| $err("input copy requires guest memory"))?;
                            let value = source
                                .variable(memory.data(&caller), key, size)
                                .map_err($err)?;
                            copy(value, memory.data_mut(&mut caller), ptr, len).map_err($err)
                        },
                    )
                    .map_err(|e| bind_error(e.to_string()))?;
            }
        }
    }};
}
