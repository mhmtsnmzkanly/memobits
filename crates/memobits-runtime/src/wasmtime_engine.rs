//! Wasmtime adapter for the existing core module execution contract.
use super::*;
use wasmtime::{
    Caller, Config, Engine, ExternType, Func, Linker, Memory, Module, Store, Trap, Val, ValType,
};

pub fn run_with_host(
    bytes: &[u8],
    export: &str,
    options: &RunOptions,
    host: &Host,
) -> Result<RunValue, RunError> {
    drive_core(bytes, export, options, host, None)
}

/// Invoke a scalar Core export on one instance until the host stops the session.
/// The first fuel allowance includes startup. Each subsequent turn receives a
/// fresh allowance. A trap or callback failure drops the instance immediately.
/// The host controls the overall event count, cancellation and wall clock.
pub fn run_turns_with_host(
    bytes: &[u8],
    export: &str,
    options: &RunOptions,
    host: &Host,
    mut after_turn: impl FnMut(i32) -> Result<bool, String>,
) -> Result<i32, RunError> {
    match drive_core(bytes, export, options, host, Some(&mut after_turn))? {
        RunValue::I32(value) => Ok(value),
        _ => unreachable!("turn signatures validated before instantiation"),
    }
}

fn drive_core(
    bytes: &[u8],
    export: &str,
    options: &RunOptions,
    host: &Host,
    mut after_turn: Option<&mut TurnCallback<'_>>,
) -> Result<RunValue, RunError> {
    let capabilities = &host.capabilities;
    let bundled = memobits_package_abi::bundled_dependencies(bytes)
        .map_err(|error| RunError::Validate(error.to_string()))?;
    let bundled_exports = bundled
        .iter()
        .map(|dependency| {
            (
                dependency.module.as_str(),
                dependency
                    .exports
                    .iter()
                    .map(String::as_str)
                    .collect::<std::collections::BTreeSet<_>>(),
            )
        })
        .collect::<std::collections::BTreeMap<_, _>>();
    let mut config = Config::new();
    config.consume_fuel(options.fuel.is_some());
    let engine = Engine::new(&config).map_err(|e| RunError::Instantiate(e.to_string()))?;
    let module = Module::new(&engine, bytes).map_err(|e| RunError::Validate(e.to_string()))?;
    for import in module.imports() {
        let enabled = provider_import_enabled(&import, host)
            || (matches!(import.ty(), ExternType::Func(_))
                && bundled_exports
                    .get(import.module())
                    .is_some_and(|exports| exports.contains(import.name())));
        if !enabled {
            return Err(RunError::UnsupportedImport {
                module: import.module().into(),
                name: import.name().into(),
            });
        }
    }
    let app_metadata = entry::application_metadata(bytes, export)?;
    let application = app_metadata.is_some();
    let metadata = match app_metadata {
        Some(metadata) => Some(metadata),
        None => entry::library_metadata(bytes, export)?.map(entry::Application::Simple),
    };
    let function_type = match module.get_export(export) {
        Some(ExternType::Func(ty)) => ty,
        _ => return Err(RunError::MissingExport(export.into())),
    };
    let params: Vec<_> = function_type.params().collect();
    let result_types: Vec<_> = function_type.results().collect();
    if !application && !params.is_empty() {
        return Err(RunError::Signature(format!(
            "'{export}' takes {} parameter(s); this runner accepts no arguments",
            params.len()
        )));
    }
    if metadata.is_some() {
        if !params.is_empty() || !matches!(result_types.as_slice(), [ValType::I32, ValType::I32]) {
            return Err(entry::invalid("unexpected entry function signature"));
        }
        if !matches!(module.get_export(entry_abi::MEMORY_EXPORT), Some(ExternType::Memory(m)) if !m.is_64())
        {
            return Err(entry::invalid("missing 32-bit entry memory export"));
        }
    } else {
        match result_types.as_slice() {
            [] | [ValType::I32 | ValType::I64 | ValType::F32 | ValType::F64] => {}
            [ty] => {
                return Err(RunError::Signature(format!(
                    "'{export}' returns an unsupported Wasm type {ty:?}"
                )));
            }
            _ => {
                return Err(RunError::Signature(format!(
                    "'{export}' returns multiple values"
                )));
            }
        }
    }
    if after_turn.is_some()
        && (metadata.is_some()
            || !params.is_empty()
            || !matches!(result_types.as_slice(), [ValType::I32]))
    {
        return Err(RunError::Signature(
            "event handlers require () -> i32".into(),
        ));
    }
    let mut store = Store::new(&engine, ());
    if let Some(fuel) = options.fuel {
        store
            .set_fuel(fuel)
            .map_err(|e| RunError::Instantiate(e.to_string()))?;
    }
    let mut linker = Linker::new(&engine);
    link_inputs!(linker, host, wasmtime::Error::msg, mut);
    link_samples!(linker, host, wasmtime::Error::msg);
    link_console_permission!(
        linker,
        capabilities,
        wasmtime::Error::msg("console permission denied")
    );
    if capabilities.contains(&HostCapability::ConsoleWriteI32) {
        linker
            .func_wrap(console::MODULE, "write_i32", console::write_i32)
            .map_err(|e| RunError::Instantiate(e.to_string()))?;
    }
    if capabilities.contains(&HostCapability::ConsoleReadScalar) {
        linker
            .func_wrap(console::MODULE, "read_scalar", || {
                console::read_scalar()
                    .map(|scalar| scalar as i32)
                    .map_err(|error| wasmtime::Error::msg(error.to_string()))
            })
            .map_err(|error| RunError::Instantiate(error.to_string()))?;
    }
    for (cap, name, operation) in [
        (
            HostCapability::ConsoleWriteScalar,
            "write_scalar",
            console::write_scalar as fn(u32) -> std::io::Result<()>,
        ),
        (
            HostCapability::ConsoleWriteByte,
            "write_byte",
            console::write_byte,
        ),
        (HostCapability::ConsoleFlush, "flush", console::flush),
    ] {
        if !capabilities.contains(&cap) {
            continue;
        }
        linker
            .func_wrap(console::MODULE, name, move |value: i32| {
                operation(value as u32).map_err(|error| wasmtime::Error::msg(error.to_string()))
            })
            .map_err(|error| RunError::Instantiate(error.to_string()))?;
    }
    if capabilities.contains(&HostCapability::ConsoleIsTerminal) {
        linker
            .func_wrap(console::MODULE, "is_terminal", |stream: i32| {
                console::is_terminal(stream as u32)
                    .map_err(|error| wasmtime::Error::msg(error.to_string()))
            })
            .map_err(|e| RunError::Instantiate(e.to_string()))?;
    }
    for (cap, name, write) in [
        (
            HostCapability::ConsoleWriteStr,
            "write_str",
            console::write_str as fn(&[u8], i32, i32) -> std::io::Result<()>,
        ),
        (
            HostCapability::ConsoleWriteError,
            "write_error",
            console::write_error,
        ),
    ] {
        if !capabilities.contains(&cap) {
            continue;
        }
        linker
            .func_wrap(
                console::MODULE,
                name,
                move |mut caller: Caller<'_, ()>, ptr: i32, len: i32| -> wasmtime::Result<()> {
                    let memory = caller
                        .get_export(entry_abi::MEMORY_EXPORT)
                        .and_then(|export| export.into_memory())
                        .ok_or_else(|| {
                            wasmtime::Error::msg(format!(
                                "memobits:console.{name} requires an exported linear memory"
                            ))
                        })?;
                    write(memory.data(&caller), ptr, len)
                        .map_err(|error| wasmtime::Error::msg(error.to_string()))
                },
            )
            .map_err(|error| RunError::Instantiate(error.to_string()))?;
    }
    if capabilities.contains(&HostCapability::ConsoleWriteBytes) {
        linker
            .func_wrap(
                console::MODULE,
                "write_bytes",
                |mut caller: Caller<'_, ()>, ptr: i32, len: i32| -> wasmtime::Result<i32> {
                    let memory = caller
                        .get_export(entry_abi::MEMORY_EXPORT)
                        .and_then(|export| export.into_memory())
                        .ok_or_else(|| {
                            wasmtime::Error::msg(
                                "memobits:console.write_bytes requires an exported linear memory",
                            )
                        })?;
                    console::write_bytes(memory.data(&caller), ptr, len)
                        .map_err(|error| wasmtime::Error::msg(error.to_string()))
                },
            )
            .map_err(|error| RunError::Instantiate(error.to_string()))?;
    }
    if capabilities.contains(&HostCapability::ConsoleReadLine) {
        let pending = std::sync::Arc::new(PendingLine::default());
        let reader = pending.clone();
        linker
            .func_wrap(console::MODULE, "read_line_len", move || {
                reader
                    .read()
                    .map_err(|error| wasmtime::Error::msg(error.to_string()))
            })
            .map_err(|error| RunError::Instantiate(error.to_string()))?;
        linker
            .func_wrap(
                console::MODULE,
                "read_line_copy",
                move |mut caller: Caller<'_, ()>, ptr: i32, len: i32| -> wasmtime::Result<()> {
                    let memory = caller
                        .get_export(entry_abi::MEMORY_EXPORT)
                        .and_then(|export| export.into_memory())
                        .ok_or_else(|| {
                            wasmtime::Error::msg(
                                "memobits:console.read_line_copy requires an exported linear memory",
                            )
                        })?;
                    pending.copy(memory.data_mut(&mut caller), ptr, len)
                        .map_err(|error| wasmtime::Error::msg(error.to_string()))
                },
            )
            .map_err(|error| RunError::Instantiate(error.to_string()))?;
    }
    if capabilities.contains(&HostCapability::ConsoleReadInto) {
        linker
            .func_wrap(
                console::MODULE,
                "read_into",
                |mut caller: Caller<'_, ()>, ptr: i32, len: i32| -> wasmtime::Result<i32> {
                    let memory = caller
                        .get_export(entry_abi::MEMORY_EXPORT)
                        .and_then(|export| export.into_memory())
                        .ok_or_else(|| {
                            wasmtime::Error::msg(
                                "memobits:console.read_into requires an exported linear memory",
                            )
                        })?;
                    console::read_into(memory.data_mut(&mut caller), ptr, len)
                        .map_err(|error| wasmtime::Error::msg(error.to_string()))
                },
            )
            .map_err(|error| RunError::Instantiate(error.to_string()))?;
    }
    if capabilities.contains(&HostCapability::ConsoleReadLineInto) {
        linker
            .func_wrap(
                console::MODULE,
                "read_line_into",
                |mut caller: Caller<'_, ()>, ptr: i32, len: i32| -> wasmtime::Result<i32> {
                    let memory = caller
                        .get_export(entry_abi::MEMORY_EXPORT)
                        .and_then(|export| export.into_memory())
                        .ok_or_else(|| {
                            wasmtime::Error::msg(
                                "memobits:console.read_line_into requires an exported linear memory",
                            )
                        })?;
                    console::read_line_into(memory.data_mut(&mut caller), ptr, len)
                        .map_err(|error| wasmtime::Error::msg(error.to_string()))
                },
            )
            .map_err(|error| RunError::Instantiate(error.to_string()))?;
    }
    instantiate_package_dependencies(&engine, &mut store, &mut linker, &module, &bundled, host)?;
    let instance = linker.instantiate(&mut store, &module).map_err(|e| {
        if e.downcast_ref::<Trap>() == Some(&Trap::OutOfFuel) {
            RunError::FuelExhausted
        } else if e.downcast_ref::<Trap>().is_some() {
            RunError::Trap(e.to_string())
        } else {
            RunError::Instantiate(e.to_string())
        }
    })?;
    let function = instance
        .get_func(&mut store, export)
        .ok_or_else(|| RunError::MissingExport(export.into()))?;
    let mut results: Vec<_> = result_types
        .iter()
        .map(|ty| Val::default_for_ty(ty).expect("validated scalar result"))
        .collect();
    loop {
        if let Err(error) = function.call(&mut store, &[], &mut results) {
            let trap = error.downcast_ref::<Trap>().copied();
            if trap == Some(Trap::OutOfFuel) {
                return Err(RunError::FuelExhausted);
            }
            let overflowed = instance
                .get_global(&mut store, STACK_OVERFLOW_EXPORT)
                .and_then(|g| g.get(&mut store).i32())
                == Some(1);
            if overflowed {
                return Err(RunError::StackOverflow);
            }
            let record = instance
                .get_global(&mut store, traps::TRAP_EXPORT)
                .and_then(|g| g.get(&mut store).i32())
                .unwrap_or(0) as u32;
            let reason = match (trap, (record & 0xff) as u8) {
                (Some(Trap::UnreachableCodeReached), code) => TrapReason::from_explicit_code(code),
                (Some(Trap::IntegerDivisionByZero), 5) => Some(TrapReason::DivisionByZero),
                (Some(Trap::IntegerDivisionByZero), 6) => Some(TrapReason::RemainderByZero),
                (Some(Trap::IntegerOverflow), 5) => Some(TrapReason::DivisionOverflow),
                _ => None,
            };
            if let (Some(reason), Some(table)) = (
                reason,
                custom_section(bytes, TRAP_SECTION).and_then(TrapTable::decode),
            ) {
                return Err(RunError::Checked {
                    reason,
                    location: table.get(record >> 8).cloned(),
                });
            }
            return Err(RunError::Trap(format!("{error:#}")));
        }
        let Some(next) = after_turn.as_mut() else {
            break;
        };
        let [Val::I32(value)] = results.as_slice() else {
            unreachable!("validated event handler");
        };
        if !next(*value).map_err(RunError::Trap)? {
            break;
        }
        if let Some(fuel) = options.fuel {
            store
                .set_fuel(fuel)
                .map_err(|e| RunError::Instantiate(e.to_string()))?;
        }
    }
    if let Some(metadata) = metadata {
        let [Val::I32(address), Val::I32(size)] = results.as_slice() else {
            unreachable!()
        };
        let memory = instance
            .get_memory(&mut store, entry_abi::MEMORY_EXPORT)
            .ok_or_else(|| entry::invalid("missing entry memory"))?;
        return metadata.read(memory.data(&store), *address as u32, *size as u32);
    }
    match results.into_iter().next() {
        None => Ok(RunValue::Unit),
        Some(Val::I32(v)) => Ok(RunValue::I32(v)),
        Some(Val::I64(v)) => Ok(RunValue::I64(v)),
        Some(Val::F32(v)) => Ok(RunValue::F32(f32::from_bits(v))),
        Some(Val::F64(v)) => Ok(RunValue::F64(f64::from_bits(v))),
        _ => unreachable!("validated scalar result"),
    }
}

fn instantiate_package_dependencies(
    engine: &Engine,
    store: &mut Store<()>,
    linker: &mut Linker<()>,
    root: &Module,
    dependencies: &[memobits_package_abi::BundledDependency],
    host: &Host,
) -> Result<(), RunError> {
    let mut pending = dependencies
        .iter()
        .map(|dependency| {
            Module::new(engine, &dependency.wasm)
                .map(|module| (dependency, module))
                .map_err(|error| RunError::Validate(error.to_string()))
        })
        .collect::<Result<Vec<_>, _>>()?;
    for (dependency, module) in &pending {
        check_dependency_policy(
            dependency,
            module.imports().map(|import| import.module()),
            host,
        )?;
    }
    link_custom!(linker, root, pending, host, wasmtime::Error::msg);
    let known_exports = dependencies
        .iter()
        .map(|dependency| {
            (
                dependency.module.as_str(),
                dependency
                    .exports
                    .iter()
                    .map(String::as_str)
                    .collect::<std::collections::BTreeSet<_>>(),
            )
        })
        .collect::<std::collections::BTreeMap<_, _>>();
    let mut instantiated = std::collections::BTreeSet::new();
    while !pending.is_empty() {
        let ready = pending.iter().position(|(dependency, module)| {
            module.imports().all(|import| {
                if is_provider(import.module()) {
                    return provider_import_enabled(&import, host);
                }
                known_exports
                    .get(import.module())
                    .is_some_and(|exports| exports.contains(import.name()))
                    && instantiated.contains(import.module())
                    && import.module() != dependency.module
            })
        });
        let Some(index) = ready else {
            let (dependency, module) = &pending[0];
            if let Some(import) = module.imports().find(|import| {
                !is_provider(import.module()) && !known_exports.contains_key(import.module())
            }) {
                return Err(RunError::UnsupportedImport {
                    module: import.module().into(),
                    name: import.name().into(),
                });
            }
            return Err(RunError::Instantiate(format!(
                "binary package dependency cycle or unresolved import while loading '{}'",
                dependency.module
            )));
        };
        let (dependency, module) = pending.remove(index);
        let instance = linker
            .instantiate(&mut *store, &module)
            .map_err(|error| RunError::Instantiate(error.to_string()))?;
        let interface = memobits_package_abi::PackageInterface::from_wasm(&dependency.wasm)
            .map_err(|error| RunError::Validate(error.to_string()))?;
        for alias in &dependency.exports {
            let export = interface
                .exports
                .iter()
                .find(|export| export.alias == *alias)
                .ok_or_else(|| RunError::Validate(format!("missing package export '{alias}'")))?;
            let function = instance
                .get_func(&mut *store, alias)
                .ok_or_else(|| RunError::Validate(format!("missing Wasm function '{alias}'")))?;
            let function = if export.signature.requires_memory_bridge() {
                string_package_bridge(
                    &mut *store,
                    &instance,
                    function,
                    &export.signature,
                    &interface.types,
                    &interface.enums,
                )?
            } else {
                function
            };
            linker
                .define(&*store, &dependency.module, alias, function)
                .map_err(|error| RunError::Instantiate(error.to_string()))?;
        }
        instantiated.insert(dependency.module.clone());
    }
    Ok(())
}

fn string_package_bridge(
    store: &mut Store<()>,
    instance: &wasmtime::Instance,
    target: Func,
    signature: &memobits_package_abi::FunctionSignature,
    package_types: &[memobits_package_abi::PackageType],
    package_enums: &[memobits_package_abi::PackageEnum],
) -> Result<Func, RunError> {
    use memobits_package_abi::{
        ValueType, PACKAGE_MEMORY_EXPORT, PACKAGE_RELEASE_EXPORT, PACKAGE_RESERVE_EXPORT,
    };

    let memory = instance
        .get_memory(&mut *store, PACKAGE_MEMORY_EXPORT)
        .ok_or_else(|| {
            RunError::Validate("owned aggregate package is missing its memory export".into())
        })?;
    let release = instance
        .get_func(&mut *store, PACKAGE_RELEASE_EXPORT)
        .ok_or_else(|| {
            RunError::Validate("owned aggregate package is missing its release export".into())
        })?;
    let reserve = instance
        .get_func(&mut *store, PACKAGE_RESERVE_EXPORT)
        .ok_or_else(|| {
            RunError::Validate("owned aggregate package is missing its reserve export".into())
        })?;
    let string_parameters = signature
        .parameters
        .iter()
        .enumerate()
        .filter_map(|(index, parameter)| {
            (parameter.ty == ValueType::String
                && parameter.access == memobits_package_abi::ParameterAccess::Owned)
                .then_some(index)
        })
        .collect::<Vec<_>>();
    let list_parameters = signature
        .parameters
        .iter()
        .enumerate()
        .filter_map(|(index, parameter)| match &parameter.ty {
            ValueType::List(element)
                if parameter.access == memobits_package_abi::ParameterAccess::Owned =>
            {
                Some((index, ValueType::List(element.clone())))
            }
            _ => None,
        })
        .collect::<Vec<_>>();
    let record_parameters = signature
        .parameters
        .iter()
        .enumerate()
        .filter_map(|(index, parameter)| match &parameter.ty {
            ValueType::Record { .. } | ValueType::Enum { .. } | ValueType::Array { .. }
                if parameter.access == memobits_package_abi::ParameterAccess::Owned =>
            {
                Some((index, parameter.ty.clone()))
            }
            _ => None,
        })
        .collect::<Vec<_>>();
    let reference_parameters = signature
        .parameters
        .iter()
        .enumerate()
        .filter_map(|(index, parameter)| {
            (parameter.access != memobits_package_abi::ParameterAccess::Owned)
                .then_some((index, parameter.ty.clone()))
        })
        .collect::<Vec<_>>();
    let package_types = package_types.to_vec();
    let package_enums = package_enums.to_vec();
    let owned_result = signature
        .result
        .as_ref()
        .filter(|ty| ty.is_owned_aggregate())
        .cloned();
    let parameter_count = signature.parameters.len();
    let ty = target.ty(&*store);

    Ok(Func::new(
        &mut *store,
        ty,
        move |mut caller, parameters, results| {
            let caller_memory = caller
                .get_export(PACKAGE_MEMORY_EXPORT)
                .and_then(|export| export.into_memory())
                .ok_or_else(|| {
                    wasmtime::Error::msg("caller is missing its package bridge memory")
                })?;
            let caller_reserve = caller
                .get_export(PACKAGE_RESERVE_EXPORT)
                .and_then(|export| export.into_func())
                .ok_or_else(|| {
                    wasmtime::Error::msg("caller is missing its package reserve export")
                })?;
            let caller_release = caller
                .get_export(PACKAGE_RELEASE_EXPORT)
                .and_then(|export| export.into_func())
                .ok_or_else(|| {
                    wasmtime::Error::msg("caller is missing its package release export")
                })?;
            let mut target_parameters = parameters.to_vec();
            let mut temporary_allocations = Vec::with_capacity(string_parameters.len() + 1);
            let mut temporary_lists = Vec::with_capacity(
                list_parameters.len() + record_parameters.len() + reference_parameters.len(),
            );

            for &index in &string_parameters {
                let source = match parameters.get(index) {
                    Some(Val::I32(pointer)) => *pointer as u32,
                    _ => {
                        return Err(wasmtime::Error::msg(
                            "String package argument is not an i32 pointer",
                        ));
                    }
                };
                let copied = copy_string_into_package(
                    &mut caller,
                    caller_memory,
                    source,
                    memory,
                    reserve,
                    release,
                    caller_release,
                );
                let (descriptor, data_block, cell_block) = match copied {
                    Ok(copied) => copied,
                    Err(error) => {
                        release_pending_string_inputs(
                            &mut caller,
                            release,
                            &temporary_allocations,
                        )?;
                        return Err(error);
                    }
                };
                target_parameters[index] = Val::I32(descriptor as i32);
                temporary_allocations.push((data_block, cell_block));
            }

            for (index, list_type) in &list_parameters {
                let source = match parameters.get(*index) {
                    Some(Val::I32(pointer)) => *pointer as u32,
                    _ => {
                        release_pending_list_inputs(
                            &mut caller,
                            memory,
                            release,
                            &mut temporary_lists,
                            &package_types,
                            &package_enums,
                        )?;
                        release_pending_string_inputs(
                            &mut caller,
                            release,
                            &temporary_allocations,
                        )?;
                        return Err(wasmtime::Error::msg(
                            "List package argument is not an i32 pointer",
                        ));
                    }
                };
                let block = match reserve_package(
                    &mut caller,
                    reserve,
                    12,
                    "callee List argument descriptor",
                ) {
                    Ok(block) => block,
                    Err(error) => {
                        release_pending_list_inputs(
                            &mut caller,
                            memory,
                            release,
                            &mut temporary_lists,
                            &package_types,
                            &package_enums,
                        )?;
                        release_pending_string_inputs(
                            &mut caller,
                            release,
                            &temporary_allocations,
                        )?;
                        return Err(error);
                    }
                };
                let descriptor = match block.checked_add(8) {
                    Some(descriptor) => descriptor,
                    None => {
                        release_package(&mut caller, release, block)?;
                        release_pending_list_inputs(
                            &mut caller,
                            memory,
                            release,
                            &mut temporary_lists,
                            &package_types,
                            &package_enums,
                        )?;
                        release_pending_string_inputs(
                            &mut caller,
                            release,
                            &temporary_allocations,
                        )?;
                        return Err(wasmtime::Error::msg("List descriptor address overflow"));
                    }
                };
                let copied = {
                    let mut access = WasmtimePackageAccess {
                        caller: &mut caller,
                    };
                    memobits_package_abi::copy_owned_value_with_aggregates(
                        &mut access,
                        caller_memory,
                        source,
                        memory,
                        reserve,
                        release,
                        descriptor,
                        list_type,
                        &package_types,
                        &package_enums,
                    )
                    .map_err(|error| format!("callee argument copy: {error}"))
                };
                if let Err(error) = copied {
                    release_package(&mut caller, release, block)?;
                    release_pending_list_inputs(
                        &mut caller,
                        memory,
                        release,
                        &mut temporary_lists,
                        &package_types,
                        &package_enums,
                    )?;
                    release_pending_string_inputs(&mut caller, release, &temporary_allocations)?;
                    return Err(wasmtime::Error::msg(error));
                }
                {
                    let mut access = WasmtimePackageAccess {
                        caller: &mut caller,
                    };
                    memobits_package_abi::release_owned_value_with_aggregates(
                        &mut access,
                        caller_memory,
                        source,
                        caller_release,
                        list_type,
                        &package_types,
                        &package_enums,
                    )
                    .map_err(wasmtime::Error::msg)?;
                }
                target_parameters[*index] = Val::I32(descriptor as i32);
                temporary_lists.push((descriptor, block, list_type.clone(), true));
            }

            for (index, record_type) in &record_parameters {
                let size = memobits_package_abi::value_storage_size(
                    record_type,
                    &package_types,
                    &package_enums,
                )
                .map_err(wasmtime::Error::msg)?;
                let source = match parameters.get(*index) {
                    Some(Val::I32(pointer)) => *pointer as u32,
                    _ => {
                        return Err(wasmtime::Error::msg(
                            "record package argument is not an i32 pointer",
                        ));
                    }
                };
                let block =
                    match reserve_package(&mut caller, reserve, size, "callee record argument") {
                        Ok(block) => block,
                        Err(error) => {
                            release_pending_list_inputs(
                                &mut caller,
                                memory,
                                release,
                                &mut temporary_lists,
                                &package_types,
                                &package_enums,
                            )?;
                            release_pending_string_inputs(
                                &mut caller,
                                release,
                                &temporary_allocations,
                            )?;
                            return Err(error);
                        }
                    };
                let pointer = block
                    .checked_add(8)
                    .ok_or_else(|| wasmtime::Error::msg("record address overflow"))?;
                let copied = {
                    let mut access = WasmtimePackageAccess {
                        caller: &mut caller,
                    };
                    memobits_package_abi::copy_owned_value_with_aggregates(
                        &mut access,
                        caller_memory,
                        source,
                        memory,
                        reserve,
                        release,
                        pointer,
                        record_type,
                        &package_types,
                        &package_enums,
                    )
                    .map_err(|error| format!("callee argument copy: {error}"))
                };
                if let Err(error) = copied {
                    release_package(&mut caller, release, block)?;
                    release_pending_list_inputs(
                        &mut caller,
                        memory,
                        release,
                        &mut temporary_lists,
                        &package_types,
                        &package_enums,
                    )?;
                    release_pending_string_inputs(&mut caller, release, &temporary_allocations)?;
                    return Err(wasmtime::Error::msg(error));
                }
                {
                    let mut access = WasmtimePackageAccess {
                        caller: &mut caller,
                    };
                    memobits_package_abi::release_owned_value_with_aggregates(
                        &mut access,
                        caller_memory,
                        source,
                        caller_release,
                        record_type,
                        &package_types,
                        &package_enums,
                    )
                    .map_err(wasmtime::Error::msg)?;
                }
                target_parameters[*index] = Val::I32(pointer as i32);
                temporary_lists.push((pointer, block, record_type.clone(), true));
            }

            for (index, reference_type) in &reference_parameters {
                let source = match parameters.get(*index) {
                    Some(Val::I32(pointer)) => *pointer as u32,
                    _ => {
                        release_pending_list_inputs(
                            &mut caller,
                            memory,
                            release,
                            &mut temporary_lists,
                            &package_types,
                            &package_enums,
                        )?;
                        release_pending_string_inputs(
                            &mut caller,
                            release,
                            &temporary_allocations,
                        )?;
                        return Err(wasmtime::Error::msg(
                            "borrowed package argument is not an i32 pointer",
                        ));
                    }
                };
                let size = memobits_package_abi::value_storage_size(
                    reference_type,
                    &package_types,
                    &package_enums,
                )
                .map_err(wasmtime::Error::msg)?;
                let block = match reserve_package(
                    &mut caller,
                    reserve,
                    size,
                    "callee reference argument",
                ) {
                    Ok(block) => block,
                    Err(error) => {
                        release_pending_list_inputs(
                            &mut caller,
                            memory,
                            release,
                            &mut temporary_lists,
                            &package_types,
                            &package_enums,
                        )?;
                        release_pending_string_inputs(
                            &mut caller,
                            release,
                            &temporary_allocations,
                        )?;
                        return Err(error);
                    }
                };
                let pointer = block.checked_add(8).ok_or_else(|| {
                    wasmtime::Error::msg("borrowed package argument address overflow")
                })?;
                let copied = {
                    let mut access = WasmtimePackageAccess {
                        caller: &mut caller,
                    };
                    memobits_package_abi::copy_value_with_aggregates(
                        &mut access,
                        caller_memory,
                        source,
                        memory,
                        reserve,
                        release,
                        pointer,
                        reference_type,
                        &package_types,
                        &package_enums,
                    )
                    .map_err(|error| format!("callee argument copy: {error}"))
                };
                if let Err(error) = copied {
                    release_package(&mut caller, release, block)?;
                    release_pending_list_inputs(
                        &mut caller,
                        memory,
                        release,
                        &mut temporary_lists,
                        &package_types,
                        &package_enums,
                    )?;
                    release_pending_string_inputs(&mut caller, release, &temporary_allocations)?;
                    return Err(wasmtime::Error::msg(error));
                }
                target_parameters[*index] = Val::I32(pointer as i32);
                temporary_lists.push((pointer, block, reference_type.clone(), false));
            }

            let result_cell = if let Some(result_type) = owned_result.as_ref() {
                let output = match parameters.get(parameter_count) {
                    Some(Val::I32(pointer)) => *pointer as u32,
                    _ => {
                        release_pending_list_inputs(
                            &mut caller,
                            memory,
                            release,
                            &mut temporary_lists,
                            &package_types,
                            &package_enums,
                        )?;
                        release_pending_string_inputs(
                            &mut caller,
                            release,
                            &temporary_allocations,
                        )?;
                        return Err(wasmtime::Error::msg(
                            "owned aggregate package result is missing its output cell",
                        ));
                    }
                };
                let result_size = memobits_package_abi::value_storage_size(
                    result_type,
                    &package_types,
                    &package_enums,
                )
                .map_err(wasmtime::Error::msg)?;
                let block = match reserve_package(
                    &mut caller,
                    reserve,
                    result_size,
                    "callee result storage",
                ) {
                    Ok(block) => block,
                    Err(error) => {
                        release_pending_list_inputs(
                            &mut caller,
                            memory,
                            release,
                            &mut temporary_lists,
                            &package_types,
                            &package_enums,
                        )?;
                        release_pending_string_inputs(
                            &mut caller,
                            release,
                            &temporary_allocations,
                        )?;
                        return Err(error);
                    }
                };
                let descriptor = match block.checked_add(8) {
                    Some(descriptor) => descriptor,
                    None => {
                        release_package(&mut caller, release, block)?;
                        release_pending_list_inputs(
                            &mut caller,
                            memory,
                            release,
                            &mut temporary_lists,
                            &package_types,
                            &package_enums,
                        )?;
                        release_pending_string_inputs(
                            &mut caller,
                            release,
                            &temporary_allocations,
                        )?;
                        return Err(wasmtime::Error::msg(
                            "owned aggregate result address overflow",
                        ));
                    }
                };
                target_parameters[parameter_count] = Val::I32(descriptor as i32);
                let borrowed_view = if result_type.borrowed_string_option().is_some()
                    || result_type.borrowed_string_record().is_some()
                    || result_type.borrowed_string_array().is_some()
                    || result_type.borrowed_string_enum().is_some()
                {
                    let caller_view = match parameters.get(parameter_count + 1) {
                        Some(Val::I32(pointer)) => *pointer as u32,
                        _ => {
                            release_package(&mut caller, release, block)?;
                            release_pending_list_inputs(
                                &mut caller,
                                memory,
                                release,
                                &mut temporary_lists,
                                &package_types,
                                &package_enums,
                            )?;
                            release_pending_string_inputs(
                                &mut caller,
                                release,
                                &temporary_allocations,
                            )?;
                            return Err(wasmtime::Error::msg(
                                "borrowed String result is missing its view output cell",
                            ));
                        }
                    };
                    let view_size = result_type
                        .borrowed_string_array()
                        .map(|(_, _, length)| length.saturating_mul(12))
                        .unwrap_or(12);
                    let view_block = match reserve_package(
                        &mut caller,
                        reserve,
                        view_size,
                        "callee borrowed string view",
                    ) {
                        Ok(block) => block,
                        Err(error) => {
                            release_package(&mut caller, release, block)?;
                            release_pending_list_inputs(
                                &mut caller,
                                memory,
                                release,
                                &mut temporary_lists,
                                &package_types,
                                &package_enums,
                            )?;
                            release_pending_string_inputs(
                                &mut caller,
                                release,
                                &temporary_allocations,
                            )?;
                            return Err(error);
                        }
                    };
                    let view_descriptor = match view_block.checked_add(8) {
                        Some(pointer) => pointer,
                        None => {
                            release_package(&mut caller, release, view_block)?;
                            release_package(&mut caller, release, block)?;
                            return Err(wasmtime::Error::msg(
                                "borrowed String view address overflow",
                            ));
                        }
                    };
                    target_parameters[parameter_count + 1] = Val::I32(view_descriptor as i32);
                    Some((view_descriptor, view_block, caller_view))
                } else {
                    None
                };
                Some((
                    descriptor,
                    block,
                    output,
                    result_type.clone(),
                    borrowed_view,
                ))
            } else {
                None
            };

            let call_result = target.call(&mut caller, &target_parameters, results);
            if let Err(error) = call_result {
                for (_, cell_block) in temporary_allocations {
                    release_package(&mut caller, release, cell_block)?;
                }
                release_borrowed_package_inputs(
                    &mut caller,
                    memory,
                    release,
                    &mut temporary_lists,
                    &package_types,
                    &package_enums,
                )?;
                if let Some((_, block, _, _, borrowed_view)) = result_cell {
                    release_package(&mut caller, release, block)?;
                    if let Some((_, view_block, _)) = borrowed_view {
                        release_package(&mut caller, release, view_block)?;
                    }
                }
                return Err(error);
            }
            for (_, cell_block) in temporary_allocations {
                release_package(&mut caller, release, cell_block)?;
            }
            let borrowed_result = result_cell.as_ref().is_some_and(|(_, _, _, ty, _)| {
                ty.borrowed_string_option().is_some()
                    || ty.borrowed_string_record().is_some()
                    || ty.borrowed_string_array().is_some()
                    || ty.borrowed_string_enum().is_some()
            });
            if !borrowed_result {
                release_borrowed_package_inputs(
                    &mut caller,
                    memory,
                    release,
                    &mut temporary_lists,
                    &package_types,
                    &package_enums,
                )?;
            }

            if let Some((descriptor, block, output, result_type, borrowed_view)) = result_cell {
                match result_type {
                    ValueType::String => copy_string_result_to_caller(
                        &mut caller,
                        memory,
                        release,
                        descriptor,
                        block,
                        caller_memory,
                        caller_reserve,
                        caller_release,
                        output,
                    )?,
                    ValueType::List(element) => {
                        let result_type = ValueType::List(element);
                        let copied = {
                            let mut access = WasmtimePackageAccess {
                                caller: &mut caller,
                            };
                            memobits_package_abi::copy_owned_value_with_aggregates(
                                &mut access,
                                memory,
                                descriptor,
                                caller_memory,
                                caller_reserve,
                                caller_release,
                                output,
                                &result_type,
                                &package_types,
                                &package_enums,
                            )
                            .map_err(|error| format!("caller result copy: {error}"))
                        };
                        let cleanup = {
                            let mut access = WasmtimePackageAccess {
                                caller: &mut caller,
                            };
                            memobits_package_abi::release_owned_value_with_aggregates(
                                &mut access,
                                memory,
                                descriptor,
                                release,
                                &result_type,
                                &package_types,
                                &package_enums,
                            )
                        };
                        release_package(&mut caller, release, block)?;
                        copied.map_err(wasmtime::Error::msg)?;
                        cleanup.map_err(wasmtime::Error::msg)?;
                    }
                    ValueType::BorrowedStringOptionRecord {
                        source_parameter,
                        depth,
                        ref module,
                        ref name,
                        ref field_path,
                    } => {
                        let (view_descriptor, view_block, caller_view) =
                            borrowed_view.expect("borrowed record result has a view cell");
                        let caller_source = match parameters.get(source_parameter as usize) {
                            Some(Val::I32(pointer)) => *pointer as u32,
                            _ => {
                                return Err(wasmtime::Error::msg(
                                    "borrowed String result source is not an i32 descriptor",
                                ))
                            }
                        };
                        let callee_source = match target_parameters.get(source_parameter as usize) {
                            Some(Val::I32(pointer)) => *pointer as u32,
                            _ => {
                                return Err(wasmtime::Error::msg(
                                    "callee borrowed String source is not an i32 descriptor",
                                ))
                            }
                        };
                        let copied = {
                            let mut access = WasmtimePackageAccess {
                                caller: &mut caller,
                            };
                            memobits_package_abi::copy_owned_value_with_aggregates(
                                &mut access,
                                memory,
                                descriptor,
                                caller_memory,
                                caller_reserve,
                                caller_release,
                                output,
                                &result_type,
                                &package_types,
                                &package_enums,
                            )
                            .map_err(|error| format!("caller result copy: {error}"))
                        };
                        let rehomed = if copied.is_ok() {
                            let mut access = WasmtimePackageAccess {
                                caller: &mut caller,
                            };
                            memobits_package_abi::rehome_borrowed_string_record_option_chain(
                                &mut access,
                                memory,
                                descriptor,
                                view_descriptor,
                                callee_source,
                                caller_memory,
                                output,
                                caller_view,
                                caller_source,
                                &package_types,
                                module,
                                name,
                                field_path,
                                depth,
                            )
                        } else {
                            Ok(())
                        };
                        let cleanup = {
                            let mut access = WasmtimePackageAccess {
                                caller: &mut caller,
                            };
                            memobits_package_abi::release_owned_value_with_aggregates(
                                &mut access,
                                memory,
                                descriptor,
                                release,
                                &result_type,
                                &package_types,
                                &package_enums,
                            )
                        };
                        release_package(&mut caller, release, block)?;
                        release_package(&mut caller, release, view_block)?;
                        release_borrowed_package_inputs(
                            &mut caller,
                            memory,
                            release,
                            &mut temporary_lists,
                            &package_types,
                            &package_enums,
                        )?;
                        copied.map_err(wasmtime::Error::msg)?;
                        rehomed.map_err(wasmtime::Error::msg)?;
                        cleanup.map_err(wasmtime::Error::msg)?;
                    }
                    ValueType::BorrowedStringOptionEnum {
                        source_parameter,
                        depth,
                        ref module,
                        ref name,
                        variant_index,
                        field_index,
                    } => {
                        let (view_descriptor, view_block, caller_view) =
                            borrowed_view.expect("borrowed enum result has a view cell");
                        let caller_source = match parameters.get(source_parameter as usize) {
                            Some(Val::I32(pointer)) => *pointer as u32,
                            _ => {
                                return Err(wasmtime::Error::msg(
                                    "borrowed String result source is not an i32 descriptor",
                                ))
                            }
                        };
                        let callee_source = match target_parameters.get(source_parameter as usize) {
                            Some(Val::I32(pointer)) => *pointer as u32,
                            _ => {
                                return Err(wasmtime::Error::msg(
                                    "callee borrowed String source is not an i32 descriptor",
                                ))
                            }
                        };
                        let copied = {
                            let mut access = WasmtimePackageAccess {
                                caller: &mut caller,
                            };
                            memobits_package_abi::copy_owned_value_with_aggregates(
                                &mut access,
                                memory,
                                descriptor,
                                caller_memory,
                                caller_reserve,
                                caller_release,
                                output,
                                &result_type,
                                &package_types,
                                &package_enums,
                            )
                            .map_err(|error| format!("caller result copy: {error}"))
                        };
                        let rehomed = if copied.is_ok() {
                            let mut access = WasmtimePackageAccess {
                                caller: &mut caller,
                            };
                            memobits_package_abi::rehome_borrowed_string_enum_option_chain(
                                &mut access,
                                memory,
                                descriptor,
                                view_descriptor,
                                callee_source,
                                caller_memory,
                                output,
                                caller_view,
                                caller_source,
                                &package_enums,
                                module,
                                name,
                                variant_index,
                                field_index,
                                depth,
                            )
                        } else {
                            Ok(())
                        };
                        let cleanup = {
                            let mut access = WasmtimePackageAccess {
                                caller: &mut caller,
                            };
                            memobits_package_abi::release_owned_value_with_aggregates(
                                &mut access,
                                memory,
                                descriptor,
                                release,
                                &result_type,
                                &package_types,
                                &package_enums,
                            )
                        };
                        release_package(&mut caller, release, block)?;
                        release_package(&mut caller, release, view_block)?;
                        release_borrowed_package_inputs(
                            &mut caller,
                            memory,
                            release,
                            &mut temporary_lists,
                            &package_types,
                            &package_enums,
                        )?;
                        copied.map_err(wasmtime::Error::msg)?;
                        rehomed.map_err(wasmtime::Error::msg)?;
                        cleanup.map_err(wasmtime::Error::msg)?;
                    }
                    ValueType::BorrowedStringOptionArray {
                        source_parameter,
                        depth,
                        length,
                    } => {
                        let (view_descriptor, view_block, caller_view) =
                            borrowed_view.expect("borrowed array result has a view cell");
                        let caller_source = match parameters.get(source_parameter as usize) {
                            Some(Val::I32(pointer)) => *pointer as u32,
                            _ => {
                                return Err(wasmtime::Error::msg(
                                    "borrowed String result source is not an i32 descriptor",
                                ))
                            }
                        };
                        let callee_source = match target_parameters.get(source_parameter as usize) {
                            Some(Val::I32(pointer)) => *pointer as u32,
                            _ => {
                                return Err(wasmtime::Error::msg(
                                    "callee borrowed String source is not an i32 descriptor",
                                ))
                            }
                        };
                        let rehomed = {
                            let mut access = WasmtimePackageAccess {
                                caller: &mut caller,
                            };
                            memobits_package_abi::rehome_borrowed_string_option_array(
                                &mut access,
                                memory,
                                descriptor,
                                view_descriptor,
                                callee_source,
                                caller_memory,
                                output,
                                caller_view,
                                caller_source,
                                depth,
                                length,
                            )
                        };
                        release_package(&mut caller, release, block)?;
                        release_package(&mut caller, release, view_block)?;
                        release_borrowed_package_inputs(
                            &mut caller,
                            memory,
                            release,
                            &mut temporary_lists,
                            &package_types,
                            &package_enums,
                        )?;
                        rehomed.map_err(wasmtime::Error::msg)?;
                    }
                    ValueType::Record { .. } | ValueType::Enum { .. } | ValueType::Array { .. } => {
                        let copied = {
                            let mut access = WasmtimePackageAccess {
                                caller: &mut caller,
                            };
                            memobits_package_abi::copy_owned_value_with_aggregates(
                                &mut access,
                                memory,
                                descriptor,
                                caller_memory,
                                caller_reserve,
                                caller_release,
                                output,
                                &result_type,
                                &package_types,
                                &package_enums,
                            )
                            .map_err(|error| format!("caller result copy: {error}"))
                        };
                        let cleanup = {
                            let mut access = WasmtimePackageAccess {
                                caller: &mut caller,
                            };
                            memobits_package_abi::release_owned_value_with_aggregates(
                                &mut access,
                                memory,
                                descriptor,
                                release,
                                &result_type,
                                &package_types,
                                &package_enums,
                            )
                        };
                        release_package(&mut caller, release, block)?;
                        copied.map_err(wasmtime::Error::msg)?;
                        cleanup.map_err(wasmtime::Error::msg)?;
                    }
                    ty if ty.borrowed_string_option().is_some() => {
                        let (source_parameter, depth) = ty.borrowed_string_option().unwrap();
                        let (view_descriptor, view_block, caller_view) =
                            borrowed_view.expect("borrowed option has a view cell");
                        let caller_source = match parameters.get(source_parameter as usize) {
                            Some(Val::I32(pointer)) => *pointer as u32,
                            _ => {
                                return Err(wasmtime::Error::msg(
                                    "borrowed String result source is not an i32 descriptor",
                                ));
                            }
                        };
                        let callee_source = match target_parameters.get(source_parameter as usize) {
                            Some(Val::I32(pointer)) => *pointer as u32,
                            _ => {
                                return Err(wasmtime::Error::msg(
                                    "callee borrowed String source is not an i32 descriptor",
                                ));
                            }
                        };
                        let rehome = {
                            let mut access = WasmtimePackageAccess {
                                caller: &mut caller,
                            };
                            memobits_package_abi::rehome_borrowed_string_option_chain(
                                &mut access,
                                memory,
                                descriptor,
                                view_descriptor,
                                callee_source,
                                caller_memory,
                                output,
                                caller_view,
                                caller_source,
                                depth,
                            )
                        };
                        release_package(&mut caller, release, block)?;
                        release_package(&mut caller, release, view_block)?;
                        release_borrowed_package_inputs(
                            &mut caller,
                            memory,
                            release,
                            &mut temporary_lists,
                            &package_types,
                            &package_enums,
                        )?;
                        rehome.map_err(wasmtime::Error::msg)?;
                    }
                    _ => unreachable!("only aggregate result types use the bridge"),
                }
            }
            Ok(())
        },
    ))
}

#[derive(Clone, Copy)]
struct StringDescriptor {
    address: u32,
    length: u32,
    allocation: u32,
}

fn read_string_descriptor(
    caller: &Caller<'_, ()>,
    memory: Memory,
    pointer: u32,
) -> wasmtime::Result<StringDescriptor> {
    let mut bytes = [0u8; 12];
    memory
        .read(caller, pointer as usize, &mut bytes)
        .map_err(|error| wasmtime::Error::msg(error.to_string()))?;
    let descriptor = StringDescriptor {
        address: u32::from_le_bytes(bytes[0..4].try_into().unwrap()),
        length: u32::from_le_bytes(bytes[4..8].try_into().unwrap()),
        allocation: u32::from_le_bytes(bytes[8..12].try_into().unwrap()),
    };
    validate_string_descriptor(caller, memory, descriptor)?;
    Ok(descriptor)
}

fn validate_string_descriptor(
    caller: &Caller<'_, ()>,
    memory: Memory,
    descriptor: StringDescriptor,
) -> wasmtime::Result<()> {
    let memory_size = memory.data_size(caller);
    let end = descriptor
        .address
        .checked_add(descriptor.length)
        .ok_or_else(|| wasmtime::Error::msg("String package value address overflow"))?;
    if end as usize > memory_size {
        return Err(wasmtime::Error::msg(
            "String package value exceeds its memory",
        ));
    }
    if descriptor.allocation != 0 {
        let expected_address = descriptor
            .allocation
            .checked_add(8)
            .ok_or_else(|| wasmtime::Error::msg("String package allocation address overflow"))?;
        let mut capacity = [0u8; 4];
        memory
            .read(caller, descriptor.allocation as usize, &mut capacity)
            .map_err(|error| wasmtime::Error::msg(error.to_string()))?;
        if !descriptor.allocation.is_multiple_of(4)
            || descriptor.address != expected_address
            || descriptor.length > u32::from_le_bytes(capacity)
        {
            return Err(wasmtime::Error::msg(
                "String package allocation metadata is invalid",
            ));
        }
    }
    Ok(())
}

fn reserve_package(
    caller: &mut Caller<'_, ()>,
    reserve: Func,
    length: u32,
    step: &str,
) -> wasmtime::Result<u32> {
    let mut result = [Val::I32(0)];
    reserve.call(caller, &[Val::I32(length as i32)], &mut result)?;
    match result[0] {
        Val::I32(pointer) if pointer != 0 => Ok(pointer as u32),
        _ => Err(wasmtime::Error::msg(package_allocation_error(step, length))),
    }
}

fn release_package(caller: &mut Caller<'_, ()>, release: Func, block: u32) -> wasmtime::Result<()> {
    release.call(caller, &[Val::I32(block as i32)], &mut [])
}

fn release_pending_string_inputs(
    caller: &mut Caller<'_, ()>,
    release: Func,
    allocations: &[(u32, u32)],
) -> wasmtime::Result<()> {
    for &(data, cell) in allocations {
        release_package(caller, release, cell)?;
        release_package(caller, release, data)?;
    }
    Ok(())
}

fn copy_string_into_package(
    caller: &mut Caller<'_, ()>,
    caller_memory: Memory,
    source_pointer: u32,
    target_memory: Memory,
    target_reserve: Func,
    target_release: Func,
    caller_release: Func,
) -> wasmtime::Result<(u32, u32, u32)> {
    let descriptor = read_string_descriptor(caller, caller_memory, source_pointer)?;
    let result = (|| {
        memobits_package_abi::validate_package_utf8(
            &mut WasmtimePackageAccess { caller },
            caller_memory,
            descriptor.address,
            descriptor.length,
            "String package argument is not valid UTF-8",
        )
        .map_err(wasmtime::Error::msg)?;
        let data_block = reserve_package(
            caller,
            target_reserve,
            descriptor.length,
            "callee string argument",
        )?;
        let data_address = match data_block.checked_add(8) {
            Some(address) => address,
            None => {
                release_package(caller, target_release, data_block)?;
                return Err(wasmtime::Error::msg("String argument address overflow"));
            }
        };
        if let Err(error) = memobits_package_abi::copy_package_bytes(
            &mut WasmtimePackageAccess { caller },
            caller_memory,
            descriptor.address,
            target_memory,
            data_address,
            descriptor.length,
        ) {
            release_package(caller, target_release, data_block)?;
            return Err(wasmtime::Error::msg(error));
        }
        let cell_block = match reserve_package(
            caller,
            target_reserve,
            12,
            "callee string argument descriptor",
        ) {
            Ok(block) => block,
            Err(error) => {
                release_package(caller, target_release, data_block)?;
                return Err(error);
            }
        };
        let Some(cell) = cell_block.checked_add(8) else {
            release_package(caller, target_release, cell_block)?;
            release_package(caller, target_release, data_block)?;
            return Err(wasmtime::Error::msg("String descriptor address overflow"));
        };
        let mut data_descriptor = [0u8; 12];
        data_descriptor[0..4].copy_from_slice(&data_address.to_le_bytes());
        data_descriptor[4..8].copy_from_slice(&descriptor.length.to_le_bytes());
        data_descriptor[8..12].copy_from_slice(&data_block.to_le_bytes());
        if let Err(error) = target_memory.write(&mut *caller, cell as usize, &data_descriptor) {
            release_package(caller, target_release, cell_block)?;
            release_package(caller, target_release, data_block)?;
            return Err(wasmtime::Error::msg(error.to_string()));
        }
        Ok((cell, data_block, cell_block))
    })();
    if descriptor.allocation != 0 {
        release_package(caller, caller_release, descriptor.allocation)?;
    }
    result
}

fn copy_string_result_to_caller(
    caller: &mut Caller<'_, ()>,
    target_memory: Memory,
    target_release: Func,
    descriptor_pointer: u32,
    descriptor_block: u32,
    caller_memory: Memory,
    caller_reserve: Func,
    caller_release: Func,
    output_pointer: u32,
) -> wasmtime::Result<()> {
    let descriptor = match read_string_descriptor(caller, target_memory, descriptor_pointer) {
        Ok(descriptor) => descriptor,
        Err(error) => {
            release_package(caller, target_release, descriptor_block)?;
            return Err(error);
        }
    };
    let result = (|| {
        memobits_package_abi::validate_package_utf8(
            &mut WasmtimePackageAccess { caller },
            target_memory,
            descriptor.address,
            descriptor.length,
            "String package result is not valid UTF-8",
        )
        .map_err(wasmtime::Error::msg)?;
        let output_block = reserve_package(
            caller,
            caller_reserve,
            descriptor.length,
            "caller string result",
        )?;
        let output_address = match output_block.checked_add(8) {
            Some(address) => address,
            None => {
                release_package(caller, caller_release, output_block)?;
                return Err(wasmtime::Error::msg("String result address overflow"));
            }
        };
        if let Err(error) = memobits_package_abi::copy_package_bytes(
            &mut WasmtimePackageAccess { caller },
            target_memory,
            descriptor.address,
            caller_memory,
            output_address,
            descriptor.length,
        ) {
            release_package(caller, caller_release, output_block)?;
            return Err(wasmtime::Error::msg(error));
        }
        let mut output_descriptor = [0u8; 12];
        output_descriptor[0..4].copy_from_slice(&output_address.to_le_bytes());
        output_descriptor[4..8].copy_from_slice(&descriptor.length.to_le_bytes());
        output_descriptor[8..12].copy_from_slice(&output_block.to_le_bytes());
        if let Err(error) =
            caller_memory.write(&mut *caller, output_pointer as usize, &output_descriptor)
        {
            release_package(caller, caller_release, output_block)?;
            return Err(wasmtime::Error::msg(error.to_string()));
        }
        Ok(())
    })();
    if descriptor.allocation != 0 {
        release_package(caller, target_release, descriptor.allocation)?;
    }
    release_package(caller, target_release, descriptor_block)?;
    result
}

struct WasmtimePackageAccess<'a, 'b> {
    caller: &'a mut Caller<'b, ()>,
}

impl memobits_package_abi::GuestMemory for WasmtimePackageAccess<'_, '_> {
    type Memory = Memory;
    type Allocator = Func;

    fn direct_memory(&self) -> Option<memobits_package_abi::DirectMemory<Self>> {
        Some(|access, memory| memory.data_mut(&mut *access.caller))
    }

    fn data_size(&self, memory: Memory) -> usize {
        memory.data_size(&*self.caller)
    }

    fn read(&mut self, memory: Memory, address: u32, bytes: &mut [u8]) -> Result<(), String> {
        memory
            .read(&*self.caller, address as usize, bytes)
            .map_err(|error| error.to_string())
    }

    fn write(&mut self, memory: Memory, address: u32, bytes: &[u8]) -> Result<(), String> {
        memory
            .write(&mut *self.caller, address as usize, bytes)
            .map_err(|error| error.to_string())
    }

    fn reserve(&mut self, _memory: Memory, reserve: Func, length: u32) -> Result<u32, String> {
        reserve_package(self.caller, reserve, length, "nested package value")
            .map_err(|error| error.to_string())
    }

    fn release(&mut self, _memory: Memory, release: Func, block: u32) -> Result<(), String> {
        release_package(self.caller, release, block).map_err(|error| error.to_string())
    }
}

fn release_pending_list_inputs(
    caller: &mut Caller<'_, ()>,
    memory: Memory,
    release: Func,
    allocations: &mut Vec<(u32, u32, memobits_package_abi::ValueType, bool)>,
    package_types: &[memobits_package_abi::PackageType],
    package_enums: &[memobits_package_abi::PackageEnum],
) -> wasmtime::Result<()> {
    for (descriptor, block, ty, _) in allocations.drain(..) {
        if ty.is_owned_aggregate() {
            let mut access = WasmtimePackageAccess { caller };
            let _ = memobits_package_abi::release_owned_value_with_aggregates(
                &mut access,
                memory,
                descriptor,
                release,
                &ty,
                package_types,
                package_enums,
            );
        }
        release_package(caller, release, block)?;
    }
    Ok(())
}

fn release_borrowed_package_inputs(
    caller: &mut Caller<'_, ()>,
    memory: Memory,
    release: Func,
    allocations: &mut Vec<(u32, u32, memobits_package_abi::ValueType, bool)>,
    package_types: &[memobits_package_abi::PackageType],
    package_enums: &[memobits_package_abi::PackageEnum],
) -> wasmtime::Result<()> {
    for (descriptor, block, ty, transferred) in allocations.drain(..) {
        let cleanup_error = if !transferred && ty.is_owned_aggregate() {
            let mut access = WasmtimePackageAccess { caller };
            memobits_package_abi::release_owned_value_with_aggregates(
                &mut access,
                memory,
                descriptor,
                release,
                &ty,
                package_types,
                package_enums,
            )
            .err()
            .map(wasmtime::Error::msg)
        } else {
            None
        };
        let block_error = release_package(caller, release, block).err();
        if let Some(error) = cleanup_error {
            return Err(error);
        }
        if let Some(error) = block_error {
            return Err(error);
        }
    }
    Ok(())
}

pub(super) fn custom_signature(
    ty: &wasmtime::FuncType,
) -> Option<memobits_host::custom::Signature> {
    use memobits_host::custom::{Kind, Signature};
    let kind = |ty| match ty {
        ValType::I32 => Some(Kind::I32),
        ValType::I64 => Some(Kind::I64),
        ValType::F32 => Some(Kind::F32),
        ValType::F64 => Some(Kind::F64),
        _ => None,
    };
    if ty.params().len() > memobits_host::custom::MAX_PARAMS || ty.results().len() > 1 {
        return None;
    }
    let params = ty.params().map(kind).collect::<Option<Vec<_>>>()?;
    let result = match ty.results().next() {
        None => None,
        Some(ty) => Some(kind(ty)?),
    };
    Some(Signature { params, result })
}
pub(super) fn custom_argument(value: &Val) -> Option<memobits_host::custom::Value> {
    use memobits_host::custom::Value;
    Some(match value {
        Val::I32(v) => Value::I32(*v),
        Val::I64(v) => Value::I64(*v),
        Val::F32(v) => Value::F32(f32::from_bits(*v)),
        Val::F64(v) => Value::F64(f64::from_bits(*v)),
        _ => return None,
    })
}
pub(super) fn custom_result(value: memobits_host::custom::Value) -> Val {
    use memobits_host::custom::Value;
    match value {
        Value::I32(v) => Val::I32(v),
        Value::I64(v) => Val::I64(v),
        Value::F32(v) => Val::F32(v.to_bits()),
        Value::F64(v) => Val::F64(v.to_bits()),
    }
}
fn provider_import_enabled(import: &wasmtime::ImportType<'_>, host: &crate::Host) -> bool {
    let ExternType::Func(ty) = import.ty() else {
        return false;
    };
    if import.module() == memobits_host::custom::MODULE {
        // link_custom validates the complete signature before instantiation.
        return host.custom.decision().is_some();
    }
    let shape = (ty.params().len(), ty.results().len());
    if let Some(wide) = host.samples.result_is_i64(import.module(), import.name()) {
        return shape == (0, 1)
            && matches!(
                (wide, ty.results().next().unwrap()),
                (true, ValType::I64) | (false, ValType::I32)
            );
    }
    let enabled = if import.module() == console::MODULE {
        console::accepts_import(&host.capabilities, import.name(), shape.0, shape.1)
    } else {
        host.inputs
            .accepts(import.module(), import.name(), shape.0, shape.1)
    };
    enabled
        && ty.params().all(|ty| matches!(ty, ValType::I32))
        && ty.results().all(|ty| matches!(ty, ValType::I32))
}

#[cfg(test)]
mod tests {
    use super::*;
    use wasm_encoder::{
        CodeSection, ExportKind, ExportSection, Function, FunctionSection, Instruction,
        Module as EncodedModule, TypeSection, ValType as EncodedValType,
    };

    fn scalar_guest() -> Vec<u8> {
        let mut module = EncodedModule::new();
        let mut types = TypeSection::new();
        types.ty().function([], [EncodedValType::I32]);
        let mut functions = FunctionSection::new();
        functions.function(0);
        let mut exports = ExportSection::new();
        exports.export("main", ExportKind::Func, 0);
        let mut code = CodeSection::new();
        let mut f = Function::new([]);
        f.instruction(&Instruction::I32Const(42));
        f.instruction(&Instruction::End);
        code.function(&f);
        module
            .section(&types)
            .section(&functions)
            .section(&exports)
            .section(&code);
        module.finish()
    }

    #[test]
    fn bundled_binary_function_imports_run_through_wasmtime() {
        assert_eq!(
            crate::exec_with_capabilities(
                &crate::tests::bundled_package_guest(),
                "main",
                &RunOptions::default(),
                &[],
            ),
            Ok(RunValue::I32(42))
        );
    }
    #[test]
    fn same_core_bytes_produce_same_scalar_and_validation_categories() {
        let bytes = scalar_guest();
        let options = RunOptions::default();
        assert_eq!(
            crate::exec_with_capabilities(&bytes, "main", &options, &[]),
            super::super::run_with(&bytes, "main", &options)
        );
        assert_eq!(
            crate::exec_with_capabilities(&bytes, "missing", &options, &[]),
            super::super::run_with(&bytes, "missing", &options)
        );
        assert!(matches!(
            crate::exec_with_capabilities(b"not wasm", "main", &options, &[]),
            Err(RunError::Validate(_))
        ));
        assert!(matches!(
            super::super::run_with(b"not wasm", "main", &options),
            Err(RunError::Validate(_))
        ));
        assert_eq!(
            crate::exec_with_capabilities(&bytes, "main", &RunOptions { fuel: None }, &[]),
            Ok(RunValue::I32(42))
        );
    }
}
