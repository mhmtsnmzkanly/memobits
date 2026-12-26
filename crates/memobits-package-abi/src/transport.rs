use crate::layout::{
    align_up, borrowed_record_field_location, element_stride, package_enum, package_record,
    value_storage_size,
};
use crate::model::{PackageEnum, PackageType, ValueType};

/// Direct linear-memory accessor used for checked primitive array transfers.
pub type DirectMemory<G> = fn(&mut G, <G as GuestMemory>::Memory) -> &mut [u8];

/// Engine-neutral access to one guest's linear memory and allocator exports.
/// The package ABI uses this to share validation, deep-copy, and cleanup rules
/// between Wasmi and Wasmtime.
pub trait GuestMemory {
    type Memory: Copy;
    type Allocator: Copy;

    /// Optional infallible access for bulk copies. The slice must cover
    /// data_size(memory) and remain stable between calls without guest code.
    /// Adapters with fallible access keep the snapshot and rollback path.
    fn direct_memory(&self) -> Option<DirectMemory<Self>>
    where
        Self: Sized,
    {
        None
    }

    fn data_size(&self, memory: Self::Memory) -> usize;
    fn read(&mut self, memory: Self::Memory, address: u32, bytes: &mut [u8]) -> Result<(), String>;
    fn write(&mut self, memory: Self::Memory, address: u32, bytes: &[u8]) -> Result<(), String>;
    fn reserve(
        &mut self,
        memory: Self::Memory,
        reserve: Self::Allocator,
        length: u32,
    ) -> Result<u32, String>;
    fn release(
        &mut self,
        memory: Self::Memory,
        release: Self::Allocator,
        block: u32,
    ) -> Result<(), String>;
}

/// Check a reserve reply against the memory size *after* the guest call.
/// The payload follows an eight-byte header. A rejected reply is never
/// eligible for rollback. Freshness remains the allocator's responsibility.
pub fn validate_reserved_block(block: u32, length: u32, memory_size: usize) -> Result<u32, String> {
    if block == 0 || !block.is_multiple_of(4) {
        return Err("invalid package allocation block".into());
    }
    let address = block
        .checked_add(8)
        .ok_or("package allocation address overflow")?;
    let end = address
        .checked_add(length)
        .ok_or("package allocation range overflow")?;
    if end as usize > memory_size {
        return Err("package allocation exceeds its memory".into());
    }
    Ok(address)
}

/// Owned data retains its allocator header when passed across the boundary.
pub fn validate_reserved_capacity(capacity: u32, length: u32) -> Result<(), String> {
    if capacity < length {
        return Err("package allocation is smaller than requested".into());
    }
    Ok(())
}

fn reserve_owned<G: GuestMemory>(
    guest: &mut G,
    memory: G::Memory,
    reserve: G::Allocator,
    length: u32,
    allocations: &mut Vec<u32>,
) -> Result<(u32, u32), String> {
    let block = guest.reserve(memory, reserve, length)?;
    let address = validate_reserved_block(block, length, guest.data_size(memory))?;
    let mut capacity = [0; 4];
    guest.read(memory, block, &mut capacity)?;
    validate_reserved_capacity(u32::from_le_bytes(capacity), length)?;
    allocations.push(block);
    Ok((block, address))
}

#[derive(Clone, Copy)]
struct OwnedDescriptor {
    address: u32,
    length: u32,
    allocation: u32,
}

/// Copy one owned aggregate descriptor into memory owned by another package.
/// Allocations made before a validation or allocation failure are rolled back.
pub fn copy_owned_value<G: GuestMemory>(
    guest: &mut G,
    source_memory: G::Memory,
    source: u32,
    target_memory: G::Memory,
    target_reserve: G::Allocator,
    target_release: G::Allocator,
    target: u32,
    ty: &ValueType,
) -> Result<(), String> {
    copy_owned_value_with_types(
        guest,
        source_memory,
        source,
        target_memory,
        target_reserve,
        target_release,
        target,
        ty,
        &[],
    )
}

/// Copy an owned aggregate using the canonical record layouts in a package interface.
pub fn copy_owned_value_with_types<G: GuestMemory>(
    guest: &mut G,
    source_memory: G::Memory,
    source: u32,
    target_memory: G::Memory,
    target_reserve: G::Allocator,
    target_release: G::Allocator,
    target: u32,
    ty: &ValueType,
    types: &[PackageType],
) -> Result<(), String> {
    copy_owned_value_with_aggregates(
        guest,
        source_memory,
        source,
        target_memory,
        target_reserve,
        target_release,
        target,
        ty,
        types,
        &[],
    )
}

const TRANSFER_BYTES: usize = 8192;

/// Validate before reserving any destination storage. Direct adapters lend
/// the existing slice. Buffered adapters reread at most three trailing bytes
/// when a scalar is split across two chunks.
pub fn validate_package_utf8<G: GuestMemory>(
    guest: &mut G,
    memory: G::Memory,
    address: u32,
    length: u32,
    invalid: &str,
) -> Result<(), String> {
    validate_range(guest, memory, address, length)?;
    if let Some(access) = guest.direct_memory() {
        let start = address as usize;
        return std::str::from_utf8(&access(guest, memory)[start..start + length as usize])
            .map(|_| ())
            .map_err(|_| invalid.to_owned());
    }
    let mut scratch = [0; TRANSFER_BYTES];
    let mut offset = 0;
    while offset < length {
        let remaining = (length - offset) as usize;
        let count = remaining.min(scratch.len());
        guest.read(memory, address + offset, &mut scratch[..count])?;
        let valid = match std::str::from_utf8(&scratch[..count]) {
            Ok(_) => count,
            Err(error) if error.error_len().is_none() && count < remaining => error.valid_up_to(),
            Err(_) => return Err(invalid.to_owned()),
        };
        offset += valid as u32;
    }
    Ok(())
}

/// Copy into a fresh, unpublished block. The caller must release the
/// block on error and keep the source stable across the transfer.
pub fn copy_package_bytes<G: GuestMemory>(
    guest: &mut G,
    source_memory: G::Memory,
    source: u32,
    target_memory: G::Memory,
    target: u32,
    size: u32,
) -> Result<(), String> {
    let memory = guest.direct_memory();
    copy_primitive_bytes(
        guest,
        source_memory,
        source,
        target_memory,
        target,
        size,
        memory,
    )
}

// Primitive payloads have no descriptors or padding to translate. Only
// unpublished heap blocks may use the fallible path: rollback owns them.
// Copy backwards for possible overlap, even for aliased handles.
fn copy_primitive_bytes<G: GuestMemory>(
    guest: &mut G,
    source_memory: G::Memory,
    source: u32,
    target_memory: G::Memory,
    target: u32,
    size: u32,
    memory: Option<DirectMemory<G>>,
) -> Result<(), String> {
    validate_range(guest, source_memory, source, size)?;
    validate_range(guest, target_memory, target, size)?;
    let mut scratch = [0u8; TRANSFER_BYTES];
    let mut remaining = size as usize;
    while remaining > 0 {
        let count = remaining.min(scratch.len());
        let offset = if target > source {
            remaining - count
        } else {
            size as usize - remaining
        };
        let from = source as usize + offset;
        let to = target as usize + offset;
        let chunk = &mut scratch[..count];
        if let Some(memory) = memory {
            chunk.copy_from_slice(&memory(guest, source_memory)[from..from + count]);
            memory(guest, target_memory)[to..to + count].copy_from_slice(chunk);
        } else {
            guest.read(source_memory, from as u32, chunk)?;
            guest.write(target_memory, to as u32, chunk)?;
        }
        remaining -= count;
    }
    Ok(())
}

pub fn copy_owned_value_with_aggregates<G: GuestMemory>(
    guest: &mut G,
    source_memory: G::Memory,
    source: u32,
    target_memory: G::Memory,
    target_reserve: G::Allocator,
    target_release: G::Allocator,
    target: u32,
    ty: &ValueType,
    types: &[PackageType],
    enums: &[PackageEnum],
) -> Result<(), String> {
    if let ValueType::Array { element, .. } = ty {
        if !element.is_owned_aggregate() {
            if let Some(memory) = guest.direct_memory() {
                // Keep the same element restrictions as the recursive path.
                element_stride(element, types, enums)?;
                return copy_primitive_bytes(
                    guest,
                    source_memory,
                    source,
                    target_memory,
                    target,
                    value_storage_size(ty, types, enums)?,
                    Some(memory),
                );
            }
        }
    }
    // Inline fields are written incrementally. Save the outer slot once,
    // including padding and inactive variant bytes. Nested heap blocks are
    // private to this copy until it succeeds, so they need no snapshots.
    let previous = match ty {
        ValueType::Array { .. }
        | ValueType::Record { .. }
        | ValueType::Enum { .. }
        | ValueType::BorrowedStringOptionRecord { .. }
        | ValueType::BorrowedStringOptionEnum { .. } => {
            let size = value_storage_size(ty, types, enums)?;
            validate_range(guest, source_memory, source, size)?;
            validate_range(guest, target_memory, target, size)?;
            let mut bytes = zeroed_bytes(size)?;
            guest.read(target_memory, target, &mut bytes)?;
            Some(bytes)
        }
        _ => None,
    };
    let mut allocations = Vec::new();
    let result = copy_value_inner(
        guest,
        source_memory,
        source,
        target_memory,
        target_reserve,
        target_release,
        target,
        ty,
        types,
        enums,
        &mut allocations,
    );
    if let Err(error) = result {
        let mut rollback_error = previous
            .as_deref()
            .and_then(|bytes| guest.write(target_memory, target, bytes).err());
        for block in allocations.into_iter().rev() {
            if let Err(reason) = guest.release(target_memory, target_release, block) {
                rollback_error.get_or_insert(reason);
            }
        }
        if let Some(reason) = rollback_error {
            return Err(format!("{error}; package copy rollback failed: {reason}"));
        }
        return Err(error);
    }
    Ok(())
}

/// Copy a package argument between module memories. Scalars are copied inline;
/// owned aggregates use their recursive descriptors and canonical layouts.
pub fn copy_value_with_aggregates<G: GuestMemory>(
    guest: &mut G,
    source_memory: G::Memory,
    source: u32,
    target_memory: G::Memory,
    target_reserve: G::Allocator,
    target_release: G::Allocator,
    target: u32,
    ty: &ValueType,
    types: &[PackageType],
    enums: &[PackageEnum],
) -> Result<(), String> {
    if ty.is_owned_aggregate() {
        return copy_owned_value_with_aggregates(
            guest,
            source_memory,
            source,
            target_memory,
            target_reserve,
            target_release,
            target,
            ty,
            types,
            enums,
        );
    }
    let size = value_storage_size(ty, types, enums)?;
    validate_range(guest, source_memory, source, size)?;
    validate_range(guest, target_memory, target, size)?;
    let mut bytes = zeroed_bytes(size)?;
    guest.read(source_memory, source, &mut bytes)?;
    guest.write(target_memory, target, &bytes)
}

/// Release an owned aggregate and clear its descriptor in place.
pub fn release_owned_value<G: GuestMemory>(
    guest: &mut G,
    memory: G::Memory,
    pointer: u32,
    release: G::Allocator,
    ty: &ValueType,
) -> Result<(), String> {
    release_owned_value_with_types(guest, memory, pointer, release, ty, &[])
}

/// Release an owned aggregate using the canonical record layouts in a package interface.
pub fn release_owned_value_with_types<G: GuestMemory>(
    guest: &mut G,
    memory: G::Memory,
    pointer: u32,
    release: G::Allocator,
    ty: &ValueType,
    types: &[PackageType],
) -> Result<(), String> {
    release_owned_value_with_aggregates(guest, memory, pointer, release, ty, types, &[])
}

pub fn release_owned_value_with_aggregates<G: GuestMemory>(
    guest: &mut G,
    memory: G::Memory,
    pointer: u32,
    release: G::Allocator,
    ty: &ValueType,
    types: &[PackageType],
    enums: &[PackageEnum],
) -> Result<(), String> {
    match ty {
        ValueType::String => {
            let descriptor = read_owned_descriptor(guest, memory, pointer)?;
            if descriptor.allocation != 0 {
                guest.release(memory, release, descriptor.allocation)?;
            }
            guest.write(memory, pointer, &[0; 12])
        }
        ValueType::Array { element, length } => {
            let stride = element_stride(element, types, enums)?;
            let size = stride
                .checked_mul(*length)
                .ok_or("array byte length overflow")?;
            validate_range(guest, memory, pointer, size)?;
            for index in 0..*length {
                let child = pointer
                    .checked_add(
                        index
                            .checked_mul(stride)
                            .ok_or("array element offset overflow")?,
                    )
                    .ok_or("array element address overflow")?;
                if element.is_owned_aggregate() {
                    release_value_inner(guest, memory, child, release, element, types, enums)?;
                }
            }
            guest.write(memory, pointer, &zeroed_bytes(size)?)
        }
        ValueType::List(element) => {
            let descriptor = read_list_descriptor(guest, memory, pointer, element, types, enums)?;
            if element.is_owned_aggregate() {
                let stride = element_stride(element, types, enums)?;
                for index in 0..descriptor.length {
                    let child = descriptor
                        .address
                        .checked_add(
                            index
                                .checked_mul(stride)
                                .ok_or("List element offset overflow")?,
                        )
                        .ok_or("List element address overflow")?;
                    release_value_inner(guest, memory, child, release, element, types, enums)?;
                }
            }
            if descriptor.allocation != 0 {
                guest.release(memory, release, descriptor.allocation)?;
            }
            guest.write(memory, pointer, &[0; 12])
        }
        ValueType::Record { .. } | ValueType::BorrowedStringOptionRecord { .. } => {
            release_record(guest, memory, pointer, release, ty, types, enums)
        }
        ValueType::Enum { .. } | ValueType::BorrowedStringOptionEnum { .. } => {
            release_enum(guest, memory, pointer, release, ty, types, enums)
        }
        _ => Err("package ABI cleanup expected an owned aggregate".into()),
    }
}

/// Convert the private `Option<borrow string>` result produced in a callee's
/// memory into the caller's frame representation. The view bytes stay in the
/// caller's original String; only the descriptor is written to caller-owned
/// storage. This keeps lexical loan ownership intact across package modules.
pub fn rehome_borrowed_string_option<G: GuestMemory>(
    guest: &mut G,
    callee_memory: G::Memory,
    callee_option: u32,
    callee_view: u32,
    callee_source: u32,
    caller_memory: G::Memory,
    caller_option: u32,
    caller_view: u32,
    caller_source: u32,
) -> Result<(), String> {
    rehome_borrowed_string_option_chain(
        guest,
        callee_memory,
        callee_option,
        callee_view,
        callee_source,
        caller_memory,
        caller_option,
        caller_view,
        caller_source,
        1,
    )
}

pub fn rehome_borrowed_string_option_chain<G: GuestMemory>(
    guest: &mut G,
    callee_memory: G::Memory,
    callee_option: u32,
    callee_view: u32,
    callee_source: u32,
    caller_memory: G::Memory,
    caller_option: u32,
    caller_view: u32,
    caller_source: u32,
    depth: u32,
) -> Result<(), String> {
    if !(1..=32).contains(&depth) {
        return Err("borrowed String option depth must be between 1 and 32".into());
    }
    let option_size = depth
        .checked_add(1)
        .and_then(|slots| slots.checked_mul(4))
        .ok_or("borrowed option size overflow")?;
    validate_range(guest, callee_memory, callee_option, option_size)?;
    validate_range(guest, callee_memory, callee_view, 12)?;
    validate_range(guest, callee_memory, callee_source, 12)?;
    validate_range(guest, caller_memory, caller_option, option_size)?;
    validate_range(guest, caller_memory, caller_view, 12)?;
    validate_range(guest, caller_memory, caller_source, 12)?;
    let mut option = zeroed_bytes(option_size)?;
    for level in 0..depth {
        let offset = level
            .checked_mul(4)
            .ok_or("borrowed option offset overflow")?;
        let mut tag = [0; 1];
        guest.read(
            callee_memory,
            callee_option
                .checked_add(offset)
                .ok_or("borrowed option address overflow")?,
            &mut tag,
        )?;
        match tag[0] {
            0 => option[offset as usize] = 0,
            1 => {
                option[offset as usize] = 1;
                guest.write(caller_memory, caller_view, &[0; 12])?;
                return guest.write(caller_memory, caller_option, &option);
            }
            _ => return Err("callee returned an invalid borrowed String option tag".into()),
        }
    }
    {
        let callee_address = read_u32_at(guest, callee_memory, callee_source)?;
        let callee_length = read_u32_at(
            guest,
            callee_memory,
            callee_source
                .checked_add(4)
                .ok_or("source descriptor overflow")?,
        )?;
        let view_address = read_u32_at(guest, callee_memory, callee_view)?;
        let view_length = read_u32_at(
            guest,
            callee_memory,
            callee_view
                .checked_add(4)
                .ok_or("view descriptor overflow")?,
        )?;
        let caller_address = read_u32_at(guest, caller_memory, caller_source)?;
        let caller_length = read_u32_at(
            guest,
            caller_memory,
            caller_source
                .checked_add(4)
                .ok_or("source descriptor overflow")?,
        )?;
        let offset = view_address
            .checked_sub(callee_address)
            .ok_or("borrowed String view precedes its source")?;
        if offset > callee_length
            || view_length > callee_length - offset
            || offset > caller_length
            || view_length > caller_length - offset
            || offset > u32::MAX - caller_address
        {
            return Err("borrowed String view exceeds its source range".into());
        }
        let caller_address = caller_address + offset;
        validate_range(guest, callee_memory, callee_address, callee_length)?;
        validate_range(guest, caller_memory, caller_address, view_length)?;
        let mut descriptor = [0; 12];
        descriptor[0..4].copy_from_slice(&caller_address.to_le_bytes());
        descriptor[4..8].copy_from_slice(&view_length.to_le_bytes());
        guest.write(caller_memory, caller_view, &descriptor)?;
        let descriptor_offset = depth
            .checked_mul(4)
            .ok_or("borrowed option descriptor offset overflow")?;
        option[descriptor_offset as usize..descriptor_offset as usize + 4]
            .copy_from_slice(&caller_view.to_le_bytes());
    }
    guest.write(caller_memory, caller_option, &option)
}

/// Re-home every Option element of a fixed borrowed-view array. The result
/// array and view-descriptor blocks use element order, so each view is copied
/// into the matching caller descriptor slot before the callee is cleaned up.
pub fn rehome_borrowed_string_option_array<G: GuestMemory>(
    guest: &mut G,
    callee_memory: G::Memory,
    callee_array: u32,
    callee_views: u32,
    callee_source: u32,
    caller_memory: G::Memory,
    caller_array: u32,
    caller_views: u32,
    caller_source: u32,
    depth: u32,
    length: u32,
) -> Result<(), String> {
    if !(1..=32).contains(&depth) || length == 0 {
        return Err(
            "borrowed String option arrays require a supported depth and non-zero length".into(),
        );
    }
    let element_size = depth
        .checked_add(1)
        .and_then(|slots| slots.checked_mul(4))
        .ok_or("borrowed option array element size overflow")?;
    let stride = align_up(element_size, 4).ok_or("borrowed option array stride overflow")?;
    let array_size = stride
        .checked_mul(length)
        .ok_or("borrowed option array size overflow")?;
    let views_size = length
        .checked_mul(12)
        .ok_or("borrowed view descriptor array size overflow")?;
    validate_range(guest, callee_memory, callee_array, array_size)?;
    validate_range(guest, callee_memory, callee_views, views_size)?;
    validate_range(guest, callee_memory, callee_source, 12)?;
    validate_range(guest, caller_memory, caller_array, array_size)?;
    validate_range(guest, caller_memory, caller_views, views_size)?;
    validate_range(guest, caller_memory, caller_source, 12)?;
    for index in 0..length {
        let element_offset = index
            .checked_mul(stride)
            .ok_or("borrowed option array element offset overflow")?;
        let view_offset = index
            .checked_mul(12)
            .ok_or("borrowed view descriptor offset overflow")?;
        rehome_borrowed_string_option_chain(
            guest,
            callee_memory,
            callee_array
                .checked_add(element_offset)
                .ok_or("callee borrowed option array address overflow")?,
            callee_views
                .checked_add(view_offset)
                .ok_or("callee borrowed view descriptor address overflow")?,
            callee_source,
            caller_memory,
            caller_array
                .checked_add(element_offset)
                .ok_or("caller borrowed option array address overflow")?,
            caller_views
                .checked_add(view_offset)
                .ok_or("caller borrowed view descriptor address overflow")?,
            caller_source,
            depth,
        )?;
    }
    Ok(())
}

pub fn rehome_borrowed_string_record_option_chain<G: GuestMemory>(
    guest: &mut G,
    callee_memory: G::Memory,
    callee_record: u32,
    callee_view: u32,
    callee_source: u32,
    caller_memory: G::Memory,
    caller_record: u32,
    caller_view: u32,
    caller_source: u32,
    types: &[PackageType],
    module: &str,
    name: &str,
    field_path: &[u32],
    depth: u32,
) -> Result<(), String> {
    let (offset, _) = borrowed_record_field_location(types, module, name, field_path)
        .map_err(|error| error.to_string())?;
    rehome_borrowed_string_option_chain(
        guest,
        callee_memory,
        callee_record
            .checked_add(offset)
            .ok_or("callee borrowed field address overflow")?,
        callee_view,
        callee_source,
        caller_memory,
        caller_record
            .checked_add(offset)
            .ok_or("caller borrowed field address overflow")?,
        caller_view,
        caller_source,
        depth,
    )
}

pub fn rehome_borrowed_string_enum_option_chain<G: GuestMemory>(
    guest: &mut G,
    callee_memory: G::Memory,
    callee_enum: u32,
    callee_view: u32,
    callee_source: u32,
    caller_memory: G::Memory,
    caller_enum: u32,
    caller_view: u32,
    caller_source: u32,
    enums: &[PackageEnum],
    module: &str,
    name: &str,
    variant_index: u32,
    field_index: u32,
    depth: u32,
) -> Result<(), String> {
    let enumeration = package_enum(enums, module, name)?;
    let field = enumeration
        .variants
        .get(variant_index as usize)
        .and_then(|variant| variant.fields.get(field_index as usize))
        .ok_or("borrowed String enum result payload is missing")?;
    if !matches!(field.ty, ValueType::BorrowedStringOptionField { depth: field_depth } if field_depth == depth)
    {
        return Err("borrowed String enum result payload has an invalid Option depth".into());
    }
    validate_range(guest, callee_memory, callee_enum, enumeration.size)?;
    validate_range(guest, caller_memory, caller_enum, enumeration.size)?;
    let (callee_tag, _) = enum_tag(guest, callee_memory, callee_enum, enumeration)?;
    let (caller_tag, _) = enum_tag(guest, caller_memory, caller_enum, enumeration)?;
    if callee_tag != caller_tag {
        return Err("borrowed String enum result copy changed its active variant".into());
    }
    if callee_tag != variant_index {
        return Ok(());
    }
    let callee_field = callee_enum
        .checked_add(field.offset)
        .ok_or("callee borrowed enum payload address overflow")?;
    let caller_field = caller_enum
        .checked_add(field.offset)
        .ok_or("caller borrowed enum payload address overflow")?;
    rehome_borrowed_string_option_chain(
        guest,
        callee_memory,
        callee_field,
        callee_view,
        callee_source,
        caller_memory,
        caller_field,
        caller_view,
        caller_source,
        depth,
    )
}

fn read_u32_at<G: GuestMemory>(
    guest: &mut G,
    memory: G::Memory,
    address: u32,
) -> Result<u32, String> {
    let mut bytes = [0; 4];
    guest.read(memory, address, &mut bytes)?;
    Ok(u32::from_le_bytes(bytes))
}

fn release_value_inner<G: GuestMemory>(
    guest: &mut G,
    memory: G::Memory,
    pointer: u32,
    release: G::Allocator,
    ty: &ValueType,
    types: &[PackageType],
    enums: &[PackageEnum],
) -> Result<(), String> {
    if ty.is_owned_aggregate() {
        release_owned_value_with_aggregates(guest, memory, pointer, release, ty, types, enums)
    } else {
        Ok(())
    }
}

fn copy_value_inner<G: GuestMemory>(
    guest: &mut G,
    source_memory: G::Memory,
    source: u32,
    target_memory: G::Memory,
    reserve: G::Allocator,
    release: G::Allocator,
    target: u32,
    ty: &ValueType,
    types: &[PackageType],
    enums: &[PackageEnum],
    allocations: &mut Vec<u32>,
) -> Result<(), String> {
    match ty {
        ValueType::String => {
            let descriptor = read_owned_descriptor(guest, source_memory, source)?;
            validate_package_utf8(
                guest,
                source_memory,
                descriptor.address,
                descriptor.length,
                "package String is not valid UTF-8",
            )?;
            let (block, address) = reserve_owned(
                guest,
                target_memory,
                reserve,
                descriptor.length,
                allocations,
            )?;
            copy_package_bytes(
                guest,
                source_memory,
                descriptor.address,
                target_memory,
                address,
                descriptor.length,
            )?;
            write_descriptor(
                guest,
                target_memory,
                target,
                OwnedDescriptor {
                    address,
                    length: descriptor.length,
                    allocation: block,
                },
            )
        }
        ValueType::List(element) => {
            let descriptor =
                read_list_descriptor(guest, source_memory, source, element, types, enums)?;
            let stride = element_stride(element, types, enums)?;
            let byte_length = descriptor
                .length
                .checked_mul(stride)
                .ok_or("List byte length overflow")?;
            if byte_length == 0 {
                return write_descriptor(
                    guest,
                    target_memory,
                    target,
                    OwnedDescriptor {
                        address: 0,
                        length: 0,
                        allocation: 0,
                    },
                );
            }
            let (block, address) =
                reserve_owned(guest, target_memory, reserve, byte_length, allocations)?;
            if element.is_owned_aggregate() {
                for index in 0..descriptor.length {
                    let offset = index
                        .checked_mul(stride)
                        .ok_or("List element offset overflow")?;
                    let source_element = descriptor
                        .address
                        .checked_add(offset)
                        .ok_or("List source address overflow")?;
                    let target_element = address
                        .checked_add(offset)
                        .ok_or("List target address overflow")?;
                    copy_value_inner(
                        guest,
                        source_memory,
                        source_element,
                        target_memory,
                        reserve,
                        release,
                        target_element,
                        element,
                        types,
                        enums,
                        allocations,
                    )?;
                }
            } else {
                copy_package_bytes(
                    guest,
                    source_memory,
                    descriptor.address,
                    target_memory,
                    address,
                    byte_length,
                )?;
            }
            // Publish only after every child succeeds. Rollback frees the
            // list block if any nested allocation or validation fails.
            write_descriptor(
                guest,
                target_memory,
                target,
                OwnedDescriptor {
                    address,
                    length: descriptor.length,
                    allocation: block,
                },
            )
        }
        ValueType::Array { element, length } => {
            let stride = element_stride(element, types, enums)?;
            let size = stride
                .checked_mul(*length)
                .ok_or("array byte length overflow")?;
            validate_range(guest, source_memory, source, size)?;
            validate_range(guest, target_memory, target, size)?;
            for index in 0..*length {
                let offset = index
                    .checked_mul(stride)
                    .ok_or("array element offset overflow")?;
                let source_element = source
                    .checked_add(offset)
                    .ok_or("array source address overflow")?;
                let target_element = target
                    .checked_add(offset)
                    .ok_or("array target address overflow")?;
                if element.is_owned_aggregate() {
                    copy_value_inner(
                        guest,
                        source_memory,
                        source_element,
                        target_memory,
                        reserve,
                        release,
                        target_element,
                        element,
                        types,
                        enums,
                        allocations,
                    )?;
                } else {
                    let mut bytes = zeroed_bytes(stride)?;
                    guest.read(source_memory, source_element, &mut bytes)?;
                    guest.write(target_memory, target_element, &bytes)?;
                }
            }
            Ok(())
        }
        ValueType::Record { .. } | ValueType::BorrowedStringOptionRecord { .. } => copy_record(
            guest,
            source_memory,
            source,
            target_memory,
            reserve,
            release,
            target,
            ty,
            types,
            enums,
            allocations,
        ),
        ValueType::Enum { .. } | ValueType::BorrowedStringOptionEnum { .. } => copy_enum(
            guest,
            source_memory,
            source,
            target_memory,
            reserve,
            release,
            target,
            ty,
            types,
            enums,
            allocations,
        ),
        _ => Err("package ABI copy expected an owned aggregate".into()),
    }
}

fn read_owned_descriptor<G: GuestMemory>(
    guest: &mut G,
    memory: G::Memory,
    pointer: u32,
) -> Result<OwnedDescriptor, String> {
    let mut bytes = [0; 12];
    guest.read(memory, pointer, &mut bytes)?;
    let descriptor = OwnedDescriptor {
        address: u32::from_le_bytes(bytes[0..4].try_into().unwrap()),
        length: u32::from_le_bytes(bytes[4..8].try_into().unwrap()),
        allocation: u32::from_le_bytes(bytes[8..12].try_into().unwrap()),
    };
    if descriptor.allocation != 0 {
        validate_allocation(guest, memory, descriptor)?;
    }
    Ok(descriptor)
}

fn read_list_descriptor<G: GuestMemory>(
    guest: &mut G,
    memory: G::Memory,
    pointer: u32,
    element: &ValueType,
    types: &[PackageType],
    enums: &[PackageEnum],
) -> Result<OwnedDescriptor, String> {
    let descriptor = read_owned_descriptor(guest, memory, pointer)?;
    let byte_length = descriptor
        .length
        .checked_mul(element_stride(element, types, enums)?)
        .ok_or("List byte length overflow")?;
    if byte_length == 0 && descriptor.allocation == 0 {
        return Ok(descriptor);
    }
    if descriptor.allocation == 0
        || descriptor.address
            != descriptor
                .allocation
                .checked_add(8)
                .ok_or("List allocation overflow")?
    {
        return Err("List package allocation metadata is invalid".into());
    }
    let mut capacity = [0; 4];
    guest.read(memory, descriptor.allocation, &mut capacity)?;
    if u32::from_le_bytes(capacity) < byte_length {
        return Err("List package allocation is smaller than its contents".into());
    }
    validate_range(guest, memory, descriptor.address, byte_length)?;
    Ok(descriptor)
}

fn validate_allocation<G: GuestMemory>(
    guest: &mut G,
    memory: G::Memory,
    descriptor: OwnedDescriptor,
) -> Result<(), String> {
    if !descriptor.allocation.is_multiple_of(4)
        || descriptor.address
            != descriptor
                .allocation
                .checked_add(8)
                .ok_or("allocation address overflow")?
    {
        return Err("owned package allocation metadata is invalid".into());
    }
    let mut capacity = [0; 4];
    guest.read(memory, descriptor.allocation, &mut capacity)?;
    if u32::from_le_bytes(capacity) < descriptor.length {
        return Err("owned package allocation is smaller than its contents".into());
    }
    validate_range(guest, memory, descriptor.address, descriptor.length)?;
    Ok(())
}

fn validate_range<G: GuestMemory>(
    guest: &G,
    memory: G::Memory,
    address: u32,
    length: u32,
) -> Result<(), String> {
    let end = address
        .checked_add(length)
        .ok_or("package memory range overflow")?;
    if end as usize > guest.data_size(memory) {
        return Err("package memory range exceeds linear memory".into());
    }
    Ok(())
}

fn zeroed_bytes(length: u32) -> Result<Vec<u8>, String> {
    let mut bytes = Vec::new();
    bytes
        .try_reserve_exact(length as usize)
        .map_err(|error| format!("cannot allocate package bridge buffer: {error}"))?;
    bytes.resize(length as usize, 0);
    Ok(bytes)
}

fn write_descriptor<G: GuestMemory>(
    guest: &mut G,
    memory: G::Memory,
    pointer: u32,
    descriptor: OwnedDescriptor,
) -> Result<(), String> {
    let mut bytes = [0; 12];
    bytes[0..4].copy_from_slice(&descriptor.address.to_le_bytes());
    bytes[4..8].copy_from_slice(&descriptor.length.to_le_bytes());
    bytes[8..12].copy_from_slice(&descriptor.allocation.to_le_bytes());
    guest.write(memory, pointer, &bytes)
}

fn copy_record<G: GuestMemory>(
    guest: &mut G,
    source_memory: G::Memory,
    source: u32,
    target_memory: G::Memory,
    reserve: G::Allocator,
    release: G::Allocator,
    target: u32,
    ty: &ValueType,
    types: &[PackageType],
    enums: &[PackageEnum],
    allocations: &mut Vec<u32>,
) -> Result<(), String> {
    let (module, name) = match ty {
        ValueType::Record { module, name }
        | ValueType::BorrowedStringOptionRecord { module, name, .. } => (module, name),
        _ => return Err("record copy requires a record type".into()),
    };
    let record = package_record(types, module, name)?;
    validate_range(guest, source_memory, source, record.size)?;
    validate_range(guest, target_memory, target, record.size)?;
    for field in &record.fields {
        let source_field = source
            .checked_add(field.offset)
            .ok_or("record field source address overflow")?;
        let target_field = target
            .checked_add(field.offset)
            .ok_or("record field target address overflow")?;
        if field.ty.is_owned_aggregate() {
            copy_value_inner(
                guest,
                source_memory,
                source_field,
                target_memory,
                reserve,
                release,
                target_field,
                &field.ty,
                types,
                enums,
                allocations,
            )?;
        } else {
            let size = value_storage_size(&field.ty, types, enums)?;
            let mut value = zeroed_bytes(size)?;
            guest.read(source_memory, source_field, &mut value)?;
            guest.write(target_memory, target_field, &value)?;
        }
    }
    Ok(())
}

fn release_record<G: GuestMemory>(
    guest: &mut G,
    memory: G::Memory,
    pointer: u32,
    release: G::Allocator,
    ty: &ValueType,
    types: &[PackageType],
    enums: &[PackageEnum],
) -> Result<(), String> {
    let (module, name) = match ty {
        ValueType::Record { module, name }
        | ValueType::BorrowedStringOptionRecord { module, name, .. } => (module, name),
        _ => return Err("record cleanup requires a record type".into()),
    };
    let record = package_record(types, module, name)?;
    validate_range(guest, memory, pointer, record.size)?;
    for field in &record.fields {
        if field.ty.is_owned_aggregate() {
            let child = pointer
                .checked_add(field.offset)
                .ok_or("record field address overflow")?;
            release_value_inner(guest, memory, child, release, &field.ty, types, enums)?;
        }
    }
    guest.write(memory, pointer, &zeroed_bytes(record.size)?)
}

fn enum_tag<G: GuestMemory>(
    guest: &mut G,
    memory: G::Memory,
    pointer: u32,
    enumeration: &PackageEnum,
) -> Result<(u32, Vec<u8>), String> {
    let mut bytes = zeroed_bytes(enumeration.tag_size)?;
    guest.read(memory, pointer, &mut bytes)?;
    let mut tag = [0; 4];
    tag[..bytes.len()].copy_from_slice(&bytes);
    let tag = u32::from_le_bytes(tag);
    if tag as usize >= enumeration.variants.len() {
        return Err(format!(
            "package enum '{}::{}' has an invalid variant tag",
            enumeration.module, enumeration.name
        ));
    }
    Ok((tag, bytes))
}

fn copy_enum<G: GuestMemory>(
    guest: &mut G,
    source_memory: G::Memory,
    source: u32,
    target_memory: G::Memory,
    reserve: G::Allocator,
    release: G::Allocator,
    target: u32,
    ty: &ValueType,
    types: &[PackageType],
    enums: &[PackageEnum],
    allocations: &mut Vec<u32>,
) -> Result<(), String> {
    let (module, name) = match ty {
        ValueType::Enum { module, name }
        | ValueType::BorrowedStringOptionEnum { module, name, .. } => (module, name),
        _ => return Err("enum copy requires an enum type".into()),
    };
    let enumeration = package_enum(enums, module, name)?;
    validate_range(guest, source_memory, source, enumeration.size)?;
    validate_range(guest, target_memory, target, enumeration.size)?;
    let (tag, tag_bytes) = enum_tag(guest, source_memory, source, enumeration)?;
    guest.write(target_memory, target, &tag_bytes)?;
    let variant = &enumeration.variants[tag as usize];
    for field in &variant.fields {
        let source_field = source
            .checked_add(field.offset)
            .ok_or("enum payload source address overflow")?;
        let target_field = target
            .checked_add(field.offset)
            .ok_or("enum payload target address overflow")?;
        if field.ty.is_owned_aggregate() {
            copy_value_inner(
                guest,
                source_memory,
                source_field,
                target_memory,
                reserve,
                release,
                target_field,
                &field.ty,
                types,
                enums,
                allocations,
            )?;
        } else {
            let size = value_storage_size(&field.ty, types, enums)?;
            let mut bytes = zeroed_bytes(size)?;
            guest.read(source_memory, source_field, &mut bytes)?;
            guest.write(target_memory, target_field, &bytes)?;
        }
    }
    Ok(())
}

fn release_enum<G: GuestMemory>(
    guest: &mut G,
    memory: G::Memory,
    pointer: u32,
    release: G::Allocator,
    ty: &ValueType,
    types: &[PackageType],
    enums: &[PackageEnum],
) -> Result<(), String> {
    let (module, name) = match ty {
        ValueType::Enum { module, name }
        | ValueType::BorrowedStringOptionEnum { module, name, .. } => (module, name),
        _ => return Err("enum cleanup requires an enum type".into()),
    };
    let enumeration = package_enum(enums, module, name)?;
    validate_range(guest, memory, pointer, enumeration.size)?;
    let (tag, _) = enum_tag(guest, memory, pointer, enumeration)?;
    for field in &enumeration.variants[tag as usize].fields {
        if field.ty.is_owned_aggregate() {
            let child = pointer
                .checked_add(field.offset)
                .ok_or("enum payload address overflow")?;
            release_value_inner(guest, memory, child, release, &field.ty, types, enums)?;
        }
    }
    guest.write(memory, pointer, &zeroed_bytes(enumeration.size)?)
}
