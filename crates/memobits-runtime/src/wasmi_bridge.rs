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

pub(super) fn reserve_cell(
    caller: &mut Caller<'_, ()>,
    memory: Memory,
    reserve: Func,
    length: u32,
    step: &str,
) -> Result<(u32, u32), WasmiError> {
    let block = reserve_package(caller, reserve, length, step)?;
    // Reserve can grow memory. Only a checked block can enter cleanup.
    let address =
        memobits_package_abi::validate_reserved_block(block, length, memory.data_size(&*caller))
            .map_err(|error| WasmiError::new(format!("{step}: {error}")))?;
    Ok((block, address))
}

fn reserve_string_data(
    caller: &mut Caller<'_, ()>,
    memory: Memory,
    reserve: Func,
    length: u32,
    step: &str,
) -> Result<(u32, u32), WasmiError> {
    let (block, address) = reserve_cell(caller, memory, reserve, length, step)?;
    let mut capacity = [0; 4];
    memory
        .read(&*caller, block as usize, &mut capacity)
        .map_err(|error| WasmiError::new(error.to_string()))?;
    memobits_package_abi::validate_reserved_capacity(u32::from_le_bytes(capacity), length)
        .map_err(|error| WasmiError::new(format!("{step}: {error}")))?;
    Ok((block, address))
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

pub(super) fn copy_string_into_package(
    caller: &mut Caller<'_, ()>,
    caller_memory: Memory,
    source_pointer: u32,
    target_memory: Memory,
    target_reserve: Func,
    target_release: Func,
    caller_release: Func,
    transfer: &mut transfer::Transfer,
) -> Result<u32, WasmiError> {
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
        let (data_block, data_address) = reserve_string_data(
            caller,
            target_memory,
            target_reserve,
            descriptor.length,
            "callee string argument",
        )?;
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
        let (cell_block, cell) = match reserve_cell(
            caller,
            target_memory,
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
        let mut data_descriptor = [0u8; 12];
        data_descriptor[0..4].copy_from_slice(&data_address.to_le_bytes());
        data_descriptor[4..8].copy_from_slice(&descriptor.length.to_le_bytes());
        data_descriptor[8..12].copy_from_slice(&data_block.to_le_bytes());
        if let Err(error) = target_memory.write(&mut *caller, cell as usize, &data_descriptor) {
            release_package(caller, target_release, cell_block)?;
            release_package(caller, target_release, data_block)?;
            return Err(WasmiError::new(error.to_string()));
        }
        transfer.string(data_block, cell_block);
        Ok(cell)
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
        let (output_block, output_address) = reserve_string_data(
            caller,
            caller_memory,
            caller_reserve,
            descriptor.length,
            "caller string result",
        )?;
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
    let contents = if descriptor.allocation != 0 {
        release_package(caller, target_release, descriptor.allocation)
    } else {
        Ok(())
    };
    let block = release_package(caller, target_release, descriptor_block);
    contents.and(block).and(result)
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

pub(super) fn custom_signature(ty: &wasmi::FuncType) -> Option<memobits_host::custom::Signature> {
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
    let params = ty
        .params()
        .iter()
        .copied()
        .map(kind)
        .collect::<Option<Vec<_>>>()?;
    let result = match ty.results().iter().copied().next() {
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
        Val::F32(v) => Value::F32(v.to_float()),
        Val::F64(v) => Value::F64(v.to_float()),
        _ => return None,
    })
}
pub(super) fn custom_result(value: memobits_host::custom::Value) -> Val {
    use memobits_host::custom::Value;
    match value {
        Value::I32(v) => Val::I32(v),
        Value::I64(v) => Val::I64(v),
        Value::F32(v) => Val::F32(v.into()),
        Value::F64(v) => Val::F64(v.into()),
    }
}
pub(super) fn provider_import_enabled(import: &wasmi::ImportType<'_>, host: &crate::Host) -> bool {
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
                (wide, ty.results()[0]),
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
        && ty.params().iter().all(|ty| matches!(ty, ValType::I32))
        && ty.results().iter().all(|ty| matches!(ty, ValType::I32))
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
