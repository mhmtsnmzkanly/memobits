//! Both engines use the same ABI for text inputs and named outputs.
macro_rules! http_operation {
    ($linker:ident, $host:ident, $op:ident, $err:path) => {{
        let inputs = $host.clone();
        $linker
            .func_wrap(
                memobits_host::http::MODULE,
                stringify!($op),
                move |id: i32| {
                    inputs
                        .as_ref()
                        .ok_or("HTTP permission denied")
                        .and_then(|client| client.$op(id as u32))
                        .map(|n| n as i32)
                        .map_err($err)
                },
            )
            .map_err(|e| RunError::Instantiate(e.to_string()))?;
    }};
}

macro_rules! link_inputs {
    ($linker:ident, $host:ident, $err:path, $($mutable:tt)?) => {{
        use memobits_host::http::MODULE as HTTP;
        use memobits_host::files::{READ, WRITE, create};
        use memobits_host::inputs::{copy, length, ARGS, ENV};
        let bind_error = RunError::Instantiate;
        let session = $host.inputs.http_session();
        for module in [ARGS, ENV, READ, WRITE, HTTP] {
            let Some(granted) = $host.inputs.decision(module) else { continue };
            $linker
                .func_wrap(module, "granted", move || i32::from(granted))
                .map_err(|e| bind_error(e.to_string()))?;
            if module == WRITE {
                let deletes=$host.inputs.writes.clone();
                $linker.func_wrap(module,"delete",move |$($mutable)? caller:Caller<'_,()>,key:i32,size:i32|{
                    if !granted{return Err($err("file output permission denied"));}
                    let memory=caller.get_export(entry_abi::MEMORY_EXPORT).and_then(|e|e.into_memory()).ok_or_else(||$err("file deletion requires guest memory"))?;
                    memobits_host::files::change(&deletes,"delete",memory.data(&caller),(key,size),(0,0)).map_err($err)
                }).map_err(|e|bind_error(e.to_string()))?;
                for operation in ["move","rename"]{
                    let outputs=$host.inputs.writes.clone();
                    $linker.func_wrap(module,operation,move |$($mutable)? caller:Caller<'_,()>,key:i32,size:i32,ptr:i32,len:i32|{
                        if !granted{return Err($err("file output permission denied"));}
                        let memory=caller.get_export(entry_abi::MEMORY_EXPORT).and_then(|e|e.into_memory()).ok_or_else(||$err("file transfer requires guest memory"))?;
                        memobits_host::files::change(&outputs,operation,memory.data(&caller),(key,size),(ptr,len)).map_err($err)
                    }).map_err(|e|bind_error(e.to_string()))?;
                }
                let outputs = $host.inputs.writes.clone();
                $linker
                    .func_wrap(module, "create", move |$($mutable)? caller: Caller<'_, ()>, key: i32, size: i32, ptr: i32, len: i32| {
                        if !granted {
                            return Err($err("file output permission denied"));
                        }
                        let memory = caller.get_export(entry_abi::MEMORY_EXPORT)
                            .and_then(|e| e.into_memory())
                            .ok_or_else(|| $err("file creation requires guest memory"))?;
                        create(&outputs, memory.data(&caller), key, size, ptr, len).map_err($err)
                    })
                    .map_err(|e| bind_error(e.to_string()))?;
                continue;
            }
            let source = $host.inputs.clone();
            let snapshot = $host.inputs.clone();
            if module == ARGS {
                let counts = snapshot.clone();
                $linker
                    .func_wrap(module, "count", move || counts.count().map_err($err))
                    .map_err(|e| bind_error(e.to_string()))?;
            } else if module == HTTP {
                http_operation!($linker, session, start, $err);
                http_operation!($linker, session, poll, $err);
                http_operation!($linker, session, close, $err);
            }
            if module == ARGS || module == HTTP {
                let client = session.clone();
                let probe = if module == HTTP { "body_len" } else { "get_len" };
                $linker
                    .func_wrap(module, probe, move |index: i32| {
                        snapshot
                            .indexed(module, client.as_ref(), index)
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
                                    $err("input lookup requires guest memory")
                                })?;
                            snapshot
                                .lookup(module, memory.data(&caller), ptr, len)
                                .and_then(length)
                                .map_err($err)
                        },
                    )
                    .map_err(|e| bind_error(e.to_string()))?;
            }
            if module == ARGS || module == HTTP {
                let client = session.clone();
                $linker
                    .func_wrap(
                        module,
                        if module == HTTP { "body_copy" } else { "get_copy" },
                        move |mut caller: Caller<'_, ()>, index: i32, ptr: i32, len: i32| {
                            if !granted {
                                return Err($err("process input permission denied"));
                            }
                            let memory = caller
                                .get_export(entry_abi::MEMORY_EXPORT)
                                .and_then(|e| e.into_memory())
                                .ok_or_else(|| $err("input copy requires guest memory"))?;
                            let value = source.indexed(module, client.as_ref(), index).map_err($err)?;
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
                                .lookup(module, memory.data(&caller), key, size)
                                .map_err($err)?;
                            copy(value, memory.data_mut(&mut caller), ptr, len).map_err($err)
                        },
                    )
                    .map_err(|e| bind_error(e.to_string()))?;
            }
        }
    }};
}
