//! Wasmi memory/package bridge helpers.
use super::*;

#[derive(Clone, Copy)]
pub(super) struct StringDescriptor {
    pub(super) address: u32,
    pub(super) length: u32,
    pub(super) allocation: u32,
}

pub(super) fn read_string_descriptor(
    caller: &Caller<'_, ()>,
    memory: Memory,
    pointer: u32,
) -> Result<StringDescriptor, WasmiError> {
    let mut bytes = [0u8; 12];
    memory
        .read(caller, pointer as usize, &mut bytes)
        .map_err(|error| WasmiError::new(error.to_string()))?;
    let descriptor = StringDescriptor {
        address: u32::from_le_bytes(bytes[0..4].try_into().unwrap()),
        length: u32::from_le_bytes(bytes[4..8].try_into().unwrap()),
        allocation: u32::from_le_bytes(bytes[8..12].try_into().unwrap()),
    };
    validate_string_descriptor(caller, memory, descriptor)?;
    Ok(descriptor)
}

pub(super) fn validate_string_descriptor(
    caller: &Caller<'_, ()>,
    memory: Memory,
    descriptor: StringDescriptor,
) -> Result<(), WasmiError> {
    let memory_size = memory.data_size(caller);
    let end = descriptor
        .address
        .checked_add(descriptor.length)
        .ok_or_else(|| WasmiError::new("String package value address overflow"))?;
    if end as usize > memory_size {
        return Err(WasmiError::new("String package value exceeds its memory"));
    }
    if descriptor.allocation != 0 {
        let expected_address = descriptor
            .allocation
            .checked_add(8)
            .ok_or_else(|| WasmiError::new("String package allocation address overflow"))?;
        let mut capacity = [0u8; 4];
        memory
            .read(caller, descriptor.allocation as usize, &mut capacity)
            .map_err(|error| WasmiError::new(error.to_string()))?;
        if !descriptor.allocation.is_multiple_of(4)
            || descriptor.address != expected_address
            || descriptor.length > u32::from_le_bytes(capacity)
        {
            return Err(WasmiError::new(
                "String package allocation metadata is invalid",
            ));
        }
    }
    Ok(())
}

pub(super) fn reserve_package(
    caller: &mut Caller<'_, ()>,
    reserve: Func,
    length: u32,
    step: &str,
) -> Result<u32, WasmiError> {
    let mut result = [Val::I32(0)];
    reserve.call(caller, &[Val::I32(length as i32)], &mut result)?;
    match result[0] {
        Val::I32(pointer) if pointer != 0 => Ok(pointer as u32),
        _ => Err(WasmiError::new(package_allocation_error(step, length))),
    }
}

pub(super) fn release_package(
    caller: &mut Caller<'_, ()>,
    release: Func,
    block: u32,
) -> Result<(), WasmiError> {
    release.call(caller, &[Val::I32(block as i32)], &mut [])
}

pub(super) fn release_pending_string_inputs(
    caller: &mut Caller<'_, ()>,
    release: Func,
    allocations: &[(u32, u32)],
) -> Result<(), WasmiError> {
    for &(data, cell) in allocations {
        release_package(caller, release, cell)?;
        release_package(caller, release, data)?;
    }
    Ok(())
}

pub(super) fn copy_string_into_package(
    caller: &mut Caller<'_, ()>,
    caller_memory: Memory,
    source_pointer: u32,
    target_memory: Memory,
    target_reserve: Func,
    target_release: Func,
    caller_release: Func,
) -> Result<(u32, u32, u32), WasmiError> {
    let descriptor = read_string_descriptor(caller, caller_memory, source_pointer)?;
    let result = (|| {
        memobits_package_abi::validate_package_utf8(
            &mut WasmiPackageAccess { caller },
            caller_memory,
            descriptor.address,
            descriptor.length,
            "String package argument is not valid UTF-8",
        )
        .map_err(WasmiError::new)?;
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
                return Err(WasmiError::new("String argument address overflow"));
            }
        };
        if let Err(error) = memobits_package_abi::copy_package_bytes(
            &mut WasmiPackageAccess { caller },
            caller_memory,
            descriptor.address,
            target_memory,
            data_address,
            descriptor.length,
        ) {
            release_package(caller, target_release, data_block)?;
            return Err(WasmiError::new(error));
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
            return Err(WasmiError::new("String descriptor address overflow"));
        };
        let mut data_descriptor = [0u8; 12];
        data_descriptor[0..4].copy_from_slice(&data_address.to_le_bytes());
        data_descriptor[4..8].copy_from_slice(&descriptor.length.to_le_bytes());
        data_descriptor[8..12].copy_from_slice(&data_block.to_le_bytes());
        if let Err(error) = target_memory.write(&mut *caller, cell as usize, &data_descriptor) {
            release_package(caller, target_release, cell_block)?;
            release_package(caller, target_release, data_block)?;
            return Err(WasmiError::new(error.to_string()));
        }
        Ok((cell, data_block, cell_block))
    })();
    if descriptor.allocation != 0 {
        release_package(caller, caller_release, descriptor.allocation)?;
    }
    result
}

pub(super) fn copy_string_result_to_caller(
    caller: &mut Caller<'_, ()>,
    target_memory: Memory,
    target_release: Func,
    descriptor_pointer: u32,
    descriptor_block: u32,
    caller_memory: Memory,
    caller_reserve: Func,
    caller_release: Func,
    output_pointer: u32,
) -> Result<(), WasmiError> {
    let descriptor = match read_string_descriptor(caller, target_memory, descriptor_pointer) {
        Ok(descriptor) => descriptor,
        Err(error) => {
            release_package(caller, target_release, descriptor_block)?;
            return Err(error);
        }
    };
    let result = (|| {
        memobits_package_abi::validate_package_utf8(
            &mut WasmiPackageAccess { caller },
            target_memory,
            descriptor.address,
            descriptor.length,
            "String package result is not valid UTF-8",
        )
        .map_err(WasmiError::new)?;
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
                return Err(WasmiError::new("String result address overflow"));
            }
        };
        if let Err(error) = memobits_package_abi::copy_package_bytes(
            &mut WasmiPackageAccess { caller },
            target_memory,
            descriptor.address,
            caller_memory,
            output_address,
            descriptor.length,
        ) {
            release_package(caller, caller_release, output_block)?;
            return Err(WasmiError::new(error));
        }
        let mut output_descriptor = [0u8; 12];
        output_descriptor[0..4].copy_from_slice(&output_address.to_le_bytes());
        output_descriptor[4..8].copy_from_slice(&descriptor.length.to_le_bytes());
        output_descriptor[8..12].copy_from_slice(&output_block.to_le_bytes());
        if let Err(error) =
            caller_memory.write(&mut *caller, output_pointer as usize, &output_descriptor)
        {
            release_package(caller, caller_release, output_block)?;
            return Err(WasmiError::new(error.to_string()));
        }
        Ok(())
    })();
    if descriptor.allocation != 0 {
        release_package(caller, target_release, descriptor.allocation)?;
    }
    release_package(caller, target_release, descriptor_block)?;
    result
}

pub(super) struct WasmiPackageAccess<'a, 'b> {
    pub(super) caller: &'a mut Caller<'b, ()>,
}

impl memobits_package_abi::GuestMemory for WasmiPackageAccess<'_, '_> {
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

pub(super) fn release_pending_list_inputs(
    caller: &mut Caller<'_, ()>,
    memory: Memory,
    release: Func,
    allocations: &mut Vec<(u32, u32, memobits_package_abi::ValueType, bool)>,
    package_types: &[memobits_package_abi::PackageType],
    package_enums: &[memobits_package_abi::PackageEnum],
) -> Result<(), WasmiError> {
    for (descriptor, block, ty, _) in allocations.drain(..) {
        if ty.is_owned_aggregate() {
            let mut access = WasmiPackageAccess { caller };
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

pub(super) fn release_borrowed_package_inputs(
    caller: &mut Caller<'_, ()>,
    memory: Memory,
    release: Func,
    allocations: &mut Vec<(u32, u32, memobits_package_abi::ValueType, bool)>,
    package_types: &[memobits_package_abi::PackageType],
    package_enums: &[memobits_package_abi::PackageEnum],
) -> Result<(), WasmiError> {
    for (descriptor, block, ty, transferred) in allocations.drain(..) {
        let cleanup_error = if !transferred && ty.is_owned_aggregate() {
            let mut access = WasmiPackageAccess { caller };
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
            .map(WasmiError::new)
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

pub(super) fn console_import_enabled(
    import: &wasmi::ImportType<'_>,
    capabilities: &[HostCapability],
) -> bool {
    let enabled = |capability| {
        capabilities.contains(&capability) || capabilities.contains(&HostCapability::ConsoleDenied)
    };
    import.module() == "memobits:console"
        && matches!(import.ty(), ExternType::Func(ty) if match import.name() {
            "write_i32" => enabled(HostCapability::ConsoleWriteI32)
                && ty.params() == [ValType::I32] && ty.results().is_empty(),
            "console_granted" => enabled(HostCapability::ConsoleGranted)
                && ty.params().is_empty() && ty.results() == [ValType::I32],
            "read_scalar" => enabled(HostCapability::ConsoleReadScalar)
                && ty.params().is_empty() && ty.results() == [ValType::I32],
            "write_scalar" => enabled(HostCapability::ConsoleWriteScalar)
                && ty.params() == [ValType::I32] && ty.results().is_empty(),
            "write_str" => enabled(HostCapability::ConsoleWriteStr)
                && ty.params() == [ValType::I32, ValType::I32] && ty.results().is_empty(),
            "read_line_len" => enabled(HostCapability::ConsoleReadLine)
                && ty.params().is_empty() && ty.results() == [ValType::I32],
            "read_line_copy" => enabled(HostCapability::ConsoleReadLine)
                && ty.params() == [ValType::I32, ValType::I32] && ty.results().is_empty(),
            "read_into" => enabled(HostCapability::ConsoleReadInto)
                && ty.params() == [ValType::I32, ValType::I32] && ty.results() == [ValType::I32],
            "read_line_into" => enabled(HostCapability::ConsoleReadLineInto)
                && ty.params() == [ValType::I32, ValType::I32] && ty.results() == [ValType::I32],
            _ => false,
        })
}

/// Interpret the trap record after a trap. Explicit checks trap with
/// `unreachable`; division sites record their code and let Wasm trap natively.
pub(super) fn checked_trap(error: &WasmiError, record: i32, module: &[u8]) -> Option<RunError> {
    let record = record as u32;
    let (code, location) = ((record & 0xff) as u8, record >> 8);
    let reason = match (error.as_trap_code()?, code) {
        (TrapCode::UnreachableCodeReached, code) => TrapReason::from_explicit_code(code)?,
        (TrapCode::IntegerDivisionByZero, 5) => TrapReason::DivisionByZero,
        (TrapCode::IntegerDivisionByZero, 6) => TrapReason::RemainderByZero,
        (TrapCode::IntegerOverflow, 5) => TrapReason::DivisionOverflow,
        _ => return None,
    };
    // Without the location table (stripped, or built by an older compiler) the
    // record cannot be trusted to mean anything: keep the generic trap.
    let table = custom_section(module, TRAP_SECTION).and_then(TrapTable::decode)?;
    Some(RunError::Checked {
        reason,
        location: table.get(location).cloned(),
    })
}

pub(super) fn classify_instantiation(error: WasmiError) -> RunError {
    if error.as_trap_code() == Some(TrapCode::OutOfFuel) {
        RunError::FuelExhausted
    } else if error.as_trap_code().is_some() {
        RunError::Trap(error.to_string())
    } else {
        RunError::Instantiate(error.to_string())
    }
}

pub(super) fn classify_call(error: WasmiError) -> RunError {
    if error.as_trap_code() == Some(TrapCode::OutOfFuel) {
        RunError::FuelExhausted
    } else {
        RunError::Trap(error.to_string())
    }
}
