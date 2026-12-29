//! Release and cleanup of owned strings, Lists and Boxes.
use super::*;

pub(crate) fn release_string_local(
    body: &mut WasmFunction,
    local: LocalId,
    layout: &FrameLayout,
    frame: Option<FrameState>,
    heap_helpers: Option<crate::string_heap::Helpers>,
) -> Result<(), String> {
    let cell = array_cell_of(layout, Slot::Local(local.0))?;
    release_string_at(
        body,
        frame.ok_or("String local requires a frame")?,
        cell.offset,
        heap_helpers,
    )
}

pub(crate) fn release_string_at(
    body: &mut WasmFunction,
    frame: FrameState,
    offset: u32,
    heap_helpers: Option<crate::string_heap::Helpers>,
) -> Result<(), String> {
    let releaser = heap_helpers.ok_or("missing String release helper")?.release;
    emit_address(body, frame, offset);
    string_descriptor::load_allocation(body);
    body.instruction(&WasmInstruction::Call(releaser));
    Ok(())
}

/// Release a List owner's elements (type-directed) and then its block.
pub(crate) fn release_list_cell(
    body: &mut WasmFunction,
    types: &[TypeDef],
    structs: &[StructLayout],
    ty: &Type,
    cell: ArrayCell,
    frame: Option<FrameState>,
    cleanup_base: u32,
    heap_helpers: Option<crate::string_heap::Helpers>,
) -> Result<(), String> {
    emit_local_string_storage_cleanup(
        body,
        types,
        structs,
        ty,
        frame.ok_or("List requires a frame")?,
        cell.offset,
        cleanup_base,
        heap_helpers,
        true,
    )
}

/// Scratch local pairs needed by one inline cleanup walk. Each helper has
/// its own locals, so its callee's depth does not add to the caller's.
/// Memoize repeated inline fields even when there is no guest allocator.
pub(crate) fn max_string_array_depth(types: &[TypeDef], ty: &Type) -> usize {
    fn depth(types: &[TypeDef], ty: &Type, root: bool, depths: &mut HashMap<u32, usize>) -> usize {
        match ty {
            Type::Array { len: 0, .. } => 0,
            Type::Array { element, .. } | Type::List(element) | Type::Box(element) => {
                1 + depth(types, element, false, depths)
            }
            // Shared parameters release old owners through the reference.
            Type::Reference { inner, .. } => depth(types, inner, false, depths),
            Type::Struct(id) | Type::Enum(id) => {
                if !root && recursive::function_index(ty, true).is_some() {
                    return 0;
                }
                if let Some(&known) = depths.get(&id.0) {
                    return known;
                }
                depths.insert(id.0, 0);
                let result = match types.get(id.0 as usize).map(|definition| &definition.kind) {
                    Some(TypeDefKind::Struct { fields }) => fields
                        .iter()
                        .map(|field| depth(types, &field.ty, false, depths))
                        .max()
                        .unwrap_or(0),
                    Some(TypeDefKind::Enum { variants }) => variants
                        .iter()
                        .flat_map(|variant| &variant.payload)
                        .map(|field| depth(types, field, false, depths))
                        .max()
                        .unwrap_or(0),
                    None => 0,
                };
                depths.insert(id.0, result);
                result
            }
            _ => 0,
        }
    }
    depth(types, ty, true, &mut HashMap::new())
}

/// Release every initialized element of the List whose descriptor sits at
/// `base_local + offset`. The block itself is released by the caller.
#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_list_elements_cleanup(
    body: &mut WasmFunction,
    types: &[TypeDef],
    structs: &[StructLayout],
    element: &Type,
    base_local: u32,
    offset: u32,
    scratch_base: u32,
    array_depth: usize,
    heap_helpers: Option<crate::string_heap::Helpers>,
) -> Result<(), String> {
    // A module without the allocator cannot contain live List blocks.
    // In that case no release helpers are installed to break recursive
    // element walks, including an otherwise empty List's clear operation.
    if heap_helpers.is_none() || !type_has_string_storage(types, element) {
        return Ok(());
    }
    let (stride, _) = aggregate_layout(structs, element)?;
    let index_local = scratch_base + 1 + (array_depth as u32) * 2;
    let child_base = index_local + 1;
    body.instruction(&WasmInstruction::I32Const(0));
    body.instruction(&WasmInstruction::LocalSet(index_local));
    body.instruction(&WasmInstruction::Block(BlockType::Empty));
    body.instruction(&WasmInstruction::Loop(BlockType::Empty));
    body.instruction(&WasmInstruction::LocalGet(index_local));
    emit_relative_address(body, base_local, offset);
    list_descriptor::load_length(body);
    body.instruction(&WasmInstruction::I32GeU);
    body.instruction(&WasmInstruction::BrIf(1));
    emit_relative_address(body, base_local, offset);
    list_descriptor::load_address(body);
    body.instruction(&WasmInstruction::LocalGet(index_local));
    body.instruction(&WasmInstruction::I32Const(stride as i32));
    body.instruction(&WasmInstruction::I32Mul);
    body.instruction(&WasmInstruction::I32Add);
    body.instruction(&WasmInstruction::LocalSet(child_base));
    emit_string_storage_cleanup(
        body,
        types,
        structs,
        element,
        child_base,
        0,
        scratch_base,
        array_depth + 1,
        heap_helpers,
        true,
    )?;
    body.instruction(&WasmInstruction::LocalGet(index_local));
    body.instruction(&WasmInstruction::I32Const(1));
    body.instruction(&WasmInstruction::I32Add);
    body.instruction(&WasmInstruction::LocalSet(index_local));
    body.instruction(&WasmInstruction::Br(0));
    body.instruction(&WasmInstruction::End);
    body.instruction(&WasmInstruction::End);
    Ok(())
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_string_storage_cleanup(
    body: &mut WasmFunction,
    types: &[TypeDef],
    structs: &[StructLayout],
    ty: &Type,
    base_local: u32,
    offset: u32,
    scratch_base: u32,
    array_depth: usize,
    heap_helpers: Option<crate::string_heap::Helpers>,
    release: bool,
) -> Result<(), String> {
    if let Some(index) = recursive::function_index(ty, release) {
        emit_relative_address(body, base_local, offset);
        body.instruction(&WasmInstruction::Call(index));
        if release && !recursive::work_mode() {
            body.instruction(&WasmInstruction::Call(recursive::drain_index()));
        }
        return Ok(());
    }
    emit_inline_string_storage_cleanup(
        body,
        types,
        structs,
        ty,
        base_local,
        offset,
        scratch_base,
        array_depth,
        heap_helpers,
        release,
    )
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_inline_string_storage_cleanup(
    body: &mut WasmFunction,
    types: &[TypeDef],
    structs: &[StructLayout],
    ty: &Type,
    base_local: u32,
    offset: u32,
    scratch_base: u32,
    array_depth: usize,
    heap_helpers: Option<crate::string_heap::Helpers>,
    release: bool,
) -> Result<(), String> {
    if !type_has_string_storage(types, ty) {
        return Ok(());
    }
    match ty {
        Type::Box(element)
            if release && recursive::work_mode() && recursive::defers(types, element) =>
        {
            // Deferred: push the block on the worklist of its kind, linking
            // through the block header's free-list word (unused while the block
            // is allocated).
            let head = recursive::head_global(true, element);
            let block = scratch_base + 2 + (array_depth as u32) * 2;
            emit_relative_address(body, base_local, offset);
            box_cell::load_block(body);
            body.instruction(&WasmInstruction::LocalTee(block));
            body.instruction(&WasmInstruction::If(BlockType::Empty));
            body.instruction(&WasmInstruction::LocalGet(block));
            body.instruction(&WasmInstruction::GlobalGet(head));
            body.instruction(&WasmInstruction::I32Store(string_heap::header_field(
                string_heap::NEXT_OFFSET,
            )));
            body.instruction(&WasmInstruction::LocalGet(block));
            body.instruction(&WasmInstruction::GlobalSet(head));
            body.instruction(&WasmInstruction::End);
        }
        Type::Box(element) => {
            if let Some(heap) = heap_helpers.filter(|_| release) {
                // Release the content, then the block; an empty (moved-out)
                // box owns nothing.
                let block = scratch_base + 2 + (array_depth as u32) * 2;
                emit_relative_address(body, base_local, offset);
                box_cell::load_block(body);
                body.instruction(&WasmInstruction::LocalTee(block));
                body.instruction(&WasmInstruction::If(BlockType::Empty));
                if type_has_string_storage(types, element) {
                    body.instruction(&WasmInstruction::LocalGet(block));
                    body.instruction(&WasmInstruction::I32Const(box_cell::CONTENT_OFFSET));
                    body.instruction(&WasmInstruction::I32Add);
                    body.instruction(&WasmInstruction::LocalSet(block));
                    emit_string_storage_cleanup(
                        body,
                        types,
                        structs,
                        element,
                        block,
                        0,
                        scratch_base,
                        array_depth + 1,
                        heap_helpers,
                        true,
                    )?;
                    emit_relative_address(body, base_local, offset);
                    box_cell::load_block(body);
                } else {
                    body.instruction(&WasmInstruction::LocalGet(block));
                }
                body.instruction(&WasmInstruction::Call(heap.release));
                body.instruction(&WasmInstruction::End);
            } else {
                // A moved-from cell must look empty to a later visit.
                emit_relative_address(body, base_local, offset);
                box_cell::clear(body);
            }
        }
        Type::List(element)
            if release && recursive::work_mode() && recursive::defers(types, element) =>
        {
            // Deferred: push the descriptor on the worklist of its kind.
            let head = recursive::head_global(false, element);
            emit_relative_address(body, base_local, offset);
            list_descriptor::load_allocation(body);
            body.instruction(&WasmInstruction::If(BlockType::Empty));
            emit_relative_address(body, base_local, offset);
            body.instruction(&WasmInstruction::GlobalGet(head));
            list_descriptor::store_address(body);
            emit_relative_address(body, base_local, offset);
            body.instruction(&WasmInstruction::GlobalSet(head));
            body.instruction(&WasmInstruction::End);
        }
        Type::List(element) => {
            if release {
                emit_list_elements_cleanup(
                    body,
                    types,
                    structs,
                    element,
                    base_local,
                    offset,
                    scratch_base,
                    array_depth,
                    heap_helpers,
                )?;
                if let Some(heap) = heap_helpers {
                    emit_relative_address(body, base_local, offset);
                    list_descriptor::load_allocation(body);
                    body.instruction(&WasmInstruction::Call(heap.release));
                }
            }
            if !release {
                // A moved-from descriptor must look empty to a later visit. A
                // released one is dead: its owner ends or is overwritten next.
                emit_relative_address(body, base_local, offset);
                list_descriptor::clear(body);
            }
        }
        Type::String => {
            if release {
                if let Some(heap) = heap_helpers {
                    emit_relative_address(body, base_local, offset);
                    string_descriptor::load_allocation(body);
                    body.instruction(&WasmInstruction::Call(heap.release));
                }
            }
            emit_relative_address(body, base_local, offset);
            body.instruction(&WasmInstruction::I32Const(0));
            string_descriptor::store_allocation(body);
        }
        Type::Array { element, len } => {
            if *len == 0 {
                return Ok(());
            }
            let (stride, _) = type_layout(&|id| structs.get(id as usize), element)?;
            let index_local = scratch_base + 1 + (array_depth as u32) * 2;
            let child_base = index_local + 1;
            body.instruction(&WasmInstruction::I32Const(0));
            body.instruction(&WasmInstruction::LocalSet(index_local));
            body.instruction(&WasmInstruction::Block(BlockType::Empty));
            body.instruction(&WasmInstruction::Loop(BlockType::Empty));
            body.instruction(&WasmInstruction::LocalGet(index_local));
            body.instruction(&WasmInstruction::I32Const(*len as i32));
            body.instruction(&WasmInstruction::I32GeU);
            body.instruction(&WasmInstruction::BrIf(1));
            emit_relative_address(body, base_local, offset);
            body.instruction(&WasmInstruction::LocalGet(index_local));
            body.instruction(&WasmInstruction::I32Const(stride as i32));
            body.instruction(&WasmInstruction::I32Mul);
            body.instruction(&WasmInstruction::I32Add);
            body.instruction(&WasmInstruction::LocalSet(child_base));
            emit_string_storage_cleanup(
                body,
                types,
                structs,
                element,
                child_base,
                0,
                scratch_base,
                array_depth + 1,
                heap_helpers,
                release,
            )?;
            body.instruction(&WasmInstruction::LocalGet(index_local));
            body.instruction(&WasmInstruction::I32Const(1));
            body.instruction(&WasmInstruction::I32Add);
            body.instruction(&WasmInstruction::LocalSet(index_local));
            body.instruction(&WasmInstruction::Br(0));
            body.instruction(&WasmInstruction::End);
            body.instruction(&WasmInstruction::End);
        }
        Type::Struct(id) => {
            let definition = types
                .get(id.0 as usize)
                .ok_or("struct type is out of range")?;
            let TypeDefKind::Struct { fields } = &definition.kind else {
                return Err("struct cleanup refers to an enum type".into());
            };
            let layout = structs
                .get(id.0 as usize)
                .ok_or("struct type is out of range")?;
            for (field, field_offset) in fields.iter().zip(&layout.offsets) {
                emit_string_storage_cleanup(
                    body,
                    types,
                    structs,
                    &field.ty,
                    base_local,
                    offset
                        .checked_add(*field_offset)
                        .ok_or(STRUCT_LAYOUT_OVERFLOW)?,
                    scratch_base,
                    array_depth,
                    heap_helpers,
                    release,
                )?;
            }
        }
        Type::Enum(id) => {
            let definition = types
                .get(id.0 as usize)
                .ok_or("enum type is out of range")?;
            let TypeDefKind::Enum { variants } = &definition.kind else {
                return Err("enum cleanup refers to a struct type".into());
            };
            let layout = structs
                .get(id.0 as usize)
                .ok_or("enum type is out of range")?;
            let enum_layout = layout.enum_layout.as_ref().ok_or("missing enum layout")?;
            for (variant_index, variant) in variants.iter().enumerate() {
                if !enum_layout
                    .string_variants
                    .get(variant_index)
                    .copied()
                    .unwrap_or(false)
                {
                    continue;
                }
                emit_relative_address(body, base_local, offset);
                match enum_layout.tag_size {
                    1 => emit_load(body, Primitive::U8),
                    2 => emit_load(body, Primitive::U16),
                    _ => emit_load(body, Primitive::U32),
                }
                body.instruction(&WasmInstruction::I32Const(variant_index as i32));
                body.instruction(&WasmInstruction::I32Eq);
                body.instruction(&WasmInstruction::If(BlockType::Empty));
                let payload_layout = enum_layout
                    .variants
                    .get(variant_index)
                    .ok_or("missing enum variant layout")?;
                for (field, field_offset) in variant.payload.iter().zip(&payload_layout.offsets) {
                    emit_string_storage_cleanup(
                        body,
                        types,
                        structs,
                        field,
                        base_local,
                        offset
                            .checked_add(*field_offset)
                            .ok_or(STRUCT_LAYOUT_OVERFLOW)?,
                        scratch_base,
                        array_depth,
                        heap_helpers,
                        release,
                    )?;
                }
                body.instruction(&WasmInstruction::End);
            }
        }
        _ => {}
    }
    Ok(())
}

pub(crate) fn emit_local_string_storage_cleanup(
    body: &mut WasmFunction,
    types: &[TypeDef],
    structs: &[StructLayout],
    ty: &Type,
    frame: FrameState,
    cell_offset: u32,
    cleanup_base: u32,
    heap_helpers: Option<crate::string_heap::Helpers>,
    release: bool,
) -> Result<(), String> {
    emit_address(body, frame, cell_offset);
    body.instruction(&WasmInstruction::LocalSet(cleanup_base));
    emit_string_storage_cleanup(
        body,
        types,
        structs,
        ty,
        cleanup_base,
        0,
        cleanup_base,
        0,
        heap_helpers,
        release,
    )
}

pub(crate) fn clear_moved_heap_source(
    body: &mut WasmFunction,
    function: &Function,
    param_count: u32,
    operand: &Operand,
    layout: &FrameLayout,
    frame: Option<FrameState>,
    types: &[TypeDef],
    cleanup_base: u32,
    heap_locals: &HashSet<LocalId>,
) -> Result<(), String> {
    let owner = match operand.source {
        Source::Local(local) => Some((local, *operand)),
        Source::Value(value) => function
            .blocks
            .iter()
            .flat_map(|block| &block.instructions)
            .find(|instruction| instruction.output == Some(value))
            .and_then(|instruction| match &instruction.kind {
                InstructionKind::Capture(Operand {
                    source: Source::Local(local),
                    mode: UseMode::Consume,
                    ..
                }) => Some((
                    *local,
                    Operand {
                        source: Source::Local(*local),
                        mode: UseMode::Consume,
                        span: operand.span,
                    },
                )),
                _ => None,
            }),
        Source::Function(_) => None,
    };
    if let Some((source, owner_operand)) = owner {
        if matches!(function.locals[source.0 as usize].ty, Type::List(_)) {
            emit_operand(body, function, param_count, &owner_operand, layout, frame)?;
            list_descriptor::clear(body);
        } else if matches!(function.locals[source.0 as usize].ty, Type::Box(_)) {
            emit_operand(body, function, param_count, &owner_operand, layout, frame)?;
            box_cell::clear(body);
        } else if heap_locals.contains(&source) {
            if type_has_string_storage(types, &function.locals[source.0 as usize].ty) {
                let cell = array_cell_of(layout, Slot::Local(source.0))?;
                emit_local_string_storage_cleanup(
                    body,
                    types,
                    &layout.structs,
                    &function.locals[source.0 as usize].ty,
                    frame.ok_or("aggregate local requires a frame")?,
                    cell.offset,
                    cleanup_base,
                    None,
                    false,
                )?;
            } else {
                emit_operand(body, function, param_count, &owner_operand, layout, frame)?;
                body.instructions().i32_const(0);
                string_descriptor::store_allocation(body);
            }
        }
    }
    Ok(())
}
