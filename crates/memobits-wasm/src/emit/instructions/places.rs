//! Instruction emission for places.
use super::*;

#[allow(unused_variables)]
pub(super) fn compile(
    ctx: &mut EmitCtx<'_>,
    instruction: &Instruction,
    output: Option<u32>,
) -> Result<(), String> {
    let EmitCtx {
        body,
        function,
        param_count,
        scratch64,
        power_count,
        search_scratch,
        cleanup_base,
        indices,
        values,
        layout,
        frame,
        strings,
        heap_locals,
        type_definitions,
        heap_copy_index,
        string_append_index,
        list_reserve_index,
        list_shrink_index,
        utf8,
        fmt,
        traps,
    } = ctx;
    let param_count = *param_count;
    let scratch64 = *scratch64;
    let power_count = *power_count;
    let search_scratch = *search_scratch;
    let cleanup_base = *cleanup_base;
    let frame = *frame;
    let heap_copy_index = *heap_copy_index;
    let string_append_index = *string_append_index;
    let list_reserve_index = *list_reserve_index;
    let list_shrink_index = *list_shrink_index;
    let utf8 = *utf8;
    let fmt = *fmt;
    match &instruction.kind {
        InstructionKind::ArrayNew { init } => {
            let value = instruction.output.ok_or("array creation lacks an output")?;
            let cell = array_cell_of(layout, Slot::Value(value.0))?;
            let frame = frame.ok_or("array cell requires frame")?;
            let Type::Array { element, len } = function.values[value.0 as usize].clone() else {
                return Err("array creation output must have an array type".into());
            };
            let (size, _) = aggregate_layout(&layout.structs, &element)?;
            match init {
                ArrayInit::Elements(elements) => {
                    if elements.len() != len as usize {
                        return Err("array literal length differs from its array type".into());
                    }
                    for (index, operand) in elements.iter().enumerate() {
                        let destination = cell
                            .offset
                            .checked_add(
                                u32::try_from(index)
                                    .ok()
                                    .and_then(|index| index.checked_mul(size))
                                    .ok_or(LAYOUT_OVERFLOW)?,
                            )
                            .ok_or(LAYOUT_OVERFLOW)?;
                        emit_address(body, frame, destination);
                        emit_operand(body, function, param_count, operand, layout, Some(frame))?;
                        match element.as_ref() {
                            Type::Primitive(kind) => emit_store(body, *kind),
                            _ => {
                                // A nested array element is copied from its cell.
                                body.instruction(&WasmInstruction::I32Const(size as i32));
                                body.instruction(&WasmInstruction::MemoryCopy {
                                    src_mem: 0,
                                    dst_mem: 0,
                                });
                            }
                        }
                        if type_has_string_storage(type_definitions, &element) {
                            clear_moved_heap_source(
                                body,
                                function,
                                param_count,
                                operand,
                                layout,
                                Some(frame),
                                type_definitions,
                                cleanup_base,
                                heap_locals,
                            )?;
                        }
                    }
                }
                ArrayInit::Zeroed => {
                    emit_address(body, frame, cell.offset);
                    body.instruction(&WasmInstruction::I32Const(0));
                    body.instruction(&WasmInstruction::I32Const(cell.size as i32));
                    body.instruction(&WasmInstruction::MemoryFill(0));
                }
            }
        }
        InstructionKind::StructNew { fields, .. } => {
            let value = instruction
                .output
                .ok_or("struct creation lacks an output")?;
            let cell = array_cell_of(layout, Slot::Value(value.0))?;
            let frame = frame.ok_or("struct cell requires frame")?;
            let Type::Struct(type_id) = function.values[value.0 as usize] else {
                return Err("struct creation output must have a struct type".into());
            };
            let struct_layout = layout
                .structs
                .get(type_id.0 as usize)
                .ok_or("struct type is out of range")?;
            if struct_layout.offsets.len() != fields.len() {
                return Err("struct creation operand count differs from its type".into());
            }
            if let Some(identity) = struct_layout.error_identity {
                emit_address(body, frame, cell.offset);
                body.instruction(&WasmInstruction::I32Const(identity as i32));
                emit_store(body, Primitive::U32);
            }
            for (index, operand) in fields.iter().enumerate() {
                let destination = cell
                    .offset
                    .checked_add(struct_layout.offsets[index])
                    .ok_or(STRUCT_LAYOUT_OVERFLOW)?;
                emit_address(body, frame, destination);
                emit_operand(body, function, param_count, operand, layout, Some(frame))?;
                match struct_layout.fields[index] {
                    FieldStorage::Primitive(kind) => emit_store(body, kind),
                    FieldStorage::Aggregate(size) => {
                        // A nested struct or array field is copied from its cell.
                        body.instruction(&WasmInstruction::I32Const(size as i32));
                        body.instruction(&WasmInstruction::MemoryCopy {
                            src_mem: 0,
                            dst_mem: 0,
                        });
                    }
                }
                let field_ty = &type_definitions[type_id.0 as usize].kind;
                let TypeDefKind::Struct { fields: declared } = field_ty else {
                    return Err("struct creation output has an enum definition".into());
                };
                let owns_nested_string = declared
                    .get(index)
                    .is_some_and(|field| type_has_string_storage(type_definitions, &field.ty));
                if owns_nested_string {
                    clear_moved_heap_source(
                        body,
                        function,
                        param_count,
                        operand,
                        layout,
                        Some(frame),
                        type_definitions,
                        cleanup_base,
                        heap_locals,
                    )?;
                }
            }
        }
        InstructionKind::EnumNew {
            variant, payload, ..
        } => {
            let value = instruction.output.ok_or("enum creation lacks an output")?;
            let cell = array_cell_of(layout, Slot::Value(value.0))?;
            let frame = frame.ok_or("enum cell requires frame")?;
            let Type::Enum(type_id) = function.values[value.0 as usize] else {
                return Err("enum creation output must have an enum type".into());
            };
            let enum_type = layout
                .structs
                .get(type_id.0 as usize)
                .ok_or("enum type is out of range")?;
            let enum_layout = enum_type
                .enum_layout
                .as_ref()
                .ok_or("enum creation names a struct type")?;
            let variant_layout = enum_layout
                .variants
                .get(*variant as usize)
                .ok_or("enum creation refers to a missing variant")?;
            if variant_layout.offsets.len() != payload.len() {
                return Err("enum creation operand count differs from its variant".into());
            }
            // Payload operands are read before the tag is written, so building
            // into the destination cell never reads a half-written enum.
            for (index, operand) in payload.iter().enumerate() {
                let destination = cell
                    .offset
                    .checked_add(variant_layout.offsets[index])
                    .ok_or(STRUCT_LAYOUT_OVERFLOW)?;
                emit_address(body, frame, destination);
                emit_operand(body, function, param_count, operand, layout, Some(frame))?;
                match variant_layout.fields[index] {
                    FieldStorage::Primitive(kind) => emit_store(body, kind),
                    FieldStorage::Aggregate(size) => {
                        body.instruction(&WasmInstruction::I32Const(size as i32));
                        body.instruction(&WasmInstruction::MemoryCopy {
                            src_mem: 0,
                            dst_mem: 0,
                        });
                    }
                }
            }
            let TypeDefKind::Enum { variants } = &type_definitions[type_id.0 as usize].kind else {
                return Err("enum creation output has a struct definition".into());
            };
            for (operand, field_ty) in payload.iter().zip(&variants[*variant as usize].payload) {
                if type_has_string_storage(type_definitions, field_ty) {
                    clear_moved_heap_source(
                        body,
                        function,
                        param_count,
                        operand,
                        layout,
                        Some(frame),
                        type_definitions,
                        cleanup_base,
                        heap_locals,
                    )?;
                }
            }
            emit_address(body, frame, cell.offset);
            body.instruction(&WasmInstruction::I32Const(*variant as i32));
            match enum_layout.tag_size {
                1 => emit_store(body, Primitive::U8),
                2 => emit_store(body, Primitive::U16),
                _ => emit_store(body, Primitive::U32),
            }
        }
        InstructionKind::Extract { base, field } => {
            let output = output.ok_or("field extraction lacks an output")?;
            let Type::Struct(type_id) = value_type(function, base)? else {
                return Err("field extraction base is not a struct".into());
            };
            let struct_layout = layout
                .structs
                .get(type_id.0 as usize)
                .ok_or("field extraction refers to a missing struct")?;
            let offset = *struct_layout
                .offsets
                .get(*field as usize)
                .ok_or("field extraction refers to a missing field")?;
            match struct_layout.fields[*field as usize] {
                FieldStorage::Primitive(kind) => {
                    emit_operand(body, function, param_count, base, layout, frame)?;
                    body.instruction(&WasmInstruction::I32Const(offset as i32));
                    body.instruction(&WasmInstruction::I32Add);
                    emit_load(body, kind);
                    body.instruction(&WasmInstruction::LocalSet(output));
                }
                FieldStorage::Aggregate(size) => {
                    // A nested struct or array moves into the output's own cell.
                    let cell = array_cell_of(layout, Slot::Value(instruction.output.unwrap().0))?;
                    let frame = frame.ok_or("aggregate cell requires frame")?;
                    emit_address(body, frame, cell.offset);
                    emit_operand(body, function, param_count, base, layout, Some(frame))?;
                    body.instruction(&WasmInstruction::I32Const(offset as i32));
                    body.instruction(&WasmInstruction::I32Add);
                    body.instruction(&WasmInstruction::I32Const(size as i32));
                    body.instruction(&WasmInstruction::MemoryCopy {
                        src_mem: 0,
                        dst_mem: 0,
                    });
                }
            }
            let is_owned_string_tuple = match base.source {
                Source::Local(local) => {
                    function.locals.get(local.0 as usize).is_some_and(|local| {
                        memobits_ir::is_string_owner_transport(type_definitions, &local.ty)
                    })
                }
                _ => false,
            };
            if base.mode == UseMode::Consume && is_owned_string_tuple {
                clear_moved_heap_source(
                    body,
                    function,
                    param_count,
                    base,
                    layout,
                    frame,
                    type_definitions,
                    cleanup_base,
                    heap_locals,
                )?;
            }
        }
        InstructionKind::EnumTag { base } => {
            let output = output.ok_or("enum tag lacks an output")?;
            let type_id = match value_type(function, base)? {
                Type::Enum(type_id) => type_id,
                Type::Reference { inner, .. } => match *inner {
                    Type::Enum(type_id) => type_id,
                    _ => return Err("enum tag base is not an enum".into()),
                },
                _ => return Err("enum tag base is not an enum".into()),
            };
            let enum_layout = layout
                .structs
                .get(type_id.0 as usize)
                .and_then(|enum_type| enum_type.enum_layout.as_ref())
                .ok_or("enum tag refers to a missing enum")?;
            emit_operand(body, function, param_count, base, layout, frame)?;
            match enum_layout.tag_size {
                1 => emit_load(body, Primitive::U8),
                2 => emit_load(body, Primitive::U16),
                _ => emit_load(body, Primitive::U32),
            }
            body.instruction(&WasmInstruction::LocalSet(output));
        }
        InstructionKind::VariantExtract {
            base,
            variant,
            field,
        } => {
            let output = output.ok_or("variant extraction lacks an output")?;
            let Type::Enum(type_id) = value_type(function, base)? else {
                return Err("variant extraction base is not an enum".into());
            };
            let enum_layout = layout
                .structs
                .get(type_id.0 as usize)
                .and_then(|enum_type| enum_type.enum_layout.as_ref())
                .ok_or("variant extraction refers to a missing enum")?;
            let variant_layout = enum_layout
                .variants
                .get(*variant as usize)
                .ok_or("variant extraction refers to a missing variant")?;
            if matches!(
                function.values[instruction.output.unwrap().0 as usize],
                Type::Reference { .. } | Type::String
            ) {
                // An inactive payload may contain arbitrary descriptor or reference bytes.
                emit_operand(body, function, param_count, base, layout, frame)?;
                emit_load(body, Primitive::U8); // Borrow Option and String Result have two variants
                body.instruction(&WasmInstruction::I32Const(*variant as i32));
                body.instruction(&WasmInstruction::I32Ne);
                body.instruction(&WasmInstruction::If(BlockType::Empty));
                body.instruction(&WasmInstruction::Unreachable);
                body.instruction(&WasmInstruction::End);
            }
            let offset = *variant_layout
                .offsets
                .get(*field as usize)
                .ok_or("variant extraction refers to a missing payload field")?;
            match variant_layout.fields[*field as usize] {
                FieldStorage::Primitive(kind) => {
                    emit_operand(body, function, param_count, base, layout, frame)?;
                    body.instruction(&WasmInstruction::I32Const(offset as i32));
                    body.instruction(&WasmInstruction::I32Add);
                    emit_load(body, kind);
                    body.instruction(&WasmInstruction::LocalSet(output));
                }
                FieldStorage::Aggregate(size) => {
                    let cell = array_cell_of(layout, Slot::Value(instruction.output.unwrap().0))?;
                    let frame = frame.ok_or("aggregate cell requires frame")?;
                    emit_address(body, frame, cell.offset);
                    emit_operand(body, function, param_count, base, layout, Some(frame))?;
                    body.instruction(&WasmInstruction::I32Const(offset as i32));
                    body.instruction(&WasmInstruction::I32Add);
                    body.instruction(&WasmInstruction::I32Const(size as i32));
                    body.instruction(&WasmInstruction::MemoryCopy {
                        src_mem: 0,
                        dst_mem: 0,
                    });
                }
            }
            if base.mode == UseMode::Consume {
                clear_moved_heap_source(
                    body,
                    function,
                    param_count,
                    base,
                    layout,
                    frame,
                    type_definitions,
                    cleanup_base,
                    heap_locals,
                )?;
            }
        }
        InstructionKind::FieldAddr { base, field, .. } => {
            let output = output.ok_or("field address lacks an output")?;
            // The base is a struct owner (its operand is the cell address) or
            // a reference to a struct (its operand is the owner's address).
            let type_id = match value_type(function, base)? {
                Type::Struct(type_id) => type_id,
                Type::Reference { inner, .. } => match *inner {
                    Type::Struct(type_id) => type_id,
                    _ => return Err("field address base is not a struct".into()),
                },
                _ => return Err("field address base is not a struct".into()),
            };
            let offset = layout
                .structs
                .get(type_id.0 as usize)
                .and_then(|struct_layout| struct_layout.offsets.get(*field as usize))
                .copied()
                .ok_or("field address refers to a missing field")?;
            emit_operand(body, function, param_count, base, layout, frame)?;
            body.instruction(&WasmInstruction::I32Const(offset as i32));
            body.instruction(&WasmInstruction::I32Add);
            body.instruction(&WasmInstruction::LocalSet(output));
        }
        InstructionKind::VariantAddr {
            base,
            variant,
            field,
            ..
        } => {
            let output = output.ok_or("variant address lacks an output")?;
            let type_id = match value_type(function, base)? {
                Type::Enum(type_id) => type_id,
                Type::Reference { inner, .. } => match *inner {
                    Type::Enum(type_id) => type_id,
                    _ => return Err("variant address base is not an enum".into()),
                },
                _ => return Err("variant address base is not an enum".into()),
            };
            let offset = layout
                .structs
                .get(type_id.0 as usize)
                .and_then(|enum_type| enum_type.enum_layout.as_ref())
                .and_then(|enum_layout| enum_layout.variants.get(*variant as usize))
                .and_then(|variant_layout| variant_layout.offsets.get(*field as usize))
                .copied()
                .ok_or("variant address refers to a missing payload field")?;
            emit_operand(body, function, param_count, base, layout, frame)?;
            body.instruction(&WasmInstruction::I32Const(offset as i32));
            body.instruction(&WasmInstruction::I32Add);
            body.instruction(&WasmInstruction::LocalSet(output));
        }
        InstructionKind::ElementAddr {
            base,
            index,
            bounds_proven,
            ..
        } => {
            let output = output.ok_or("element address lacks an output")?;
            // The base is an array owner (its operand is the cell address) or a
            // reference to an array (its operand is the owner's address). A List
            // owner or reference yields its descriptor address; the length and
            // the element block are read from the descriptor.
            let base_type = value_type(function, base)?;
            let collection = match &base_type {
                Type::Reference { inner, .. } => inner.as_ref(),
                owner => owner,
            };
            if matches!(collection, Type::Box(_)) {
                // The value of a live box: its block address plus the offset
                // of the content. The index is the constant 0 and unchecked.
                emit_operand(body, function, param_count, base, layout, frame)?;
                box_cell::load_block(body);
                body.instruction(&WasmInstruction::I32Const(box_cell::CONTENT_OFFSET));
                body.instruction(&WasmInstruction::I32Add);
                body.instruction(&WasmInstruction::LocalSet(output));
                return Ok(());
            }
            let (len, element) = match collection {
                Type::Array { element, len } => (Some(*len), element.as_ref()),
                Type::List(element) => (None, element.as_ref()),
                _ => return Err("element address base is not an array or List".into()),
            };
            let (size, _) = aggregate_layout(&layout.structs, element)?;
            let wide = matches!(
                value_type(function, index)?,
                Type::Primitive(Primitive::I64 | Primitive::U64)
            );
            if !bounds_proven {
                let site = traps.site(instruction.span);
                // The unsigned comparison also rejects negative indices. The index
                // operand is read-only, so it is re-read for the address computation.
                emit_operand(body, function, param_count, index, layout, frame)?;
                match len {
                    Some(len) if wide => {
                        body.instruction(&WasmInstruction::I64Const(i64::from(len)));
                        body.instruction(&WasmInstruction::I64GeU);
                    }
                    Some(len) => {
                        body.instruction(&WasmInstruction::I32Const(len as i32));
                        body.instruction(&WasmInstruction::I32GeU);
                    }
                    None => {
                        emit_operand(body, function, param_count, base, layout, frame)?;
                        list_descriptor::load_length(body);
                        if wide {
                            body.instruction(&WasmInstruction::I64ExtendI32U);
                            body.instruction(&WasmInstruction::I64GeU);
                        } else {
                            body.instruction(&WasmInstruction::I32GeU);
                        }
                    }
                }
                trap_if(body, site, TrapReason::IndexOutOfBounds);
            }
            emit_operand(body, function, param_count, base, layout, frame)?;
            if len.is_none() {
                list_descriptor::load_address(body);
            }
            emit_operand(body, function, param_count, index, layout, frame)?;
            if wide {
                body.instruction(&WasmInstruction::I32WrapI64);
            }
            body.instruction(&WasmInstruction::I32Const(size as i32));
            body.instruction(&WasmInstruction::I32Mul);
            body.instruction(&WasmInstruction::I32Add);
            body.instruction(&WasmInstruction::LocalSet(output));
        }
        InstructionKind::Borrow { owner, .. } => {
            if let Source::Local(local) = owner.source {
                if let Some(slot) = layout.slots.get(&local.0) {
                    emit_address(body, frame.ok_or("owner cell requires frame")?, slot.offset);
                } else {
                    emit_operand(body, function, param_count, owner, layout, frame)?;
                }
            } else {
                emit_operand(body, function, param_count, owner, layout, frame)?;
            }
            body.instruction(&WasmInstruction::LocalSet(
                output.ok_or("borrow lacks output")?,
            ));
        }
        InstructionKind::ClosureNew {
            function: target,
            captures,
        } => {
            let output_id = instruction.output.ok_or("closure lacks an output")?;
            let offset = *layout
                .closures
                .get(&output_id.0)
                .ok_or("closure has no environment cell")?;
            let frame = frame.ok_or("closure environment requires a frame")?;
            for (index, capture) in captures.iter().enumerate() {
                emit_address(body, frame, offset + 4 * index as u32);
                emit_operand(body, function, param_count, capture, layout, Some(frame))?;
                body.instruction(&WasmInstruction::I32Store(MemArg {
                    offset: 0,
                    align: 2,
                    target: wasm_encoder::MemArgTarget::Memory(0),
                    ordering: None,
                }));
            }
            // (environment address << 32) | table slot
            emit_address(body, frame, offset);
            body.instruction(&WasmInstruction::I64ExtendI32U);
            body.instruction(&WasmInstruction::I64Const(32));
            body.instruction(&WasmInstruction::I64Shl);
            body.instruction(&WasmInstruction::I64Const(i64::from(
                *values
                    .slots
                    .get(&target.0)
                    .ok_or("closure function has no table slot")?,
            )));
            body.instruction(&WasmInstruction::I64Or);
            body.instruction(&WasmInstruction::LocalSet(
                output.ok_or("closure lacks output")?,
            ));
        }
        InstructionKind::ClosureOwned {
            function: target,
            env,
            ..
        } => {
            // ((box block + content offset) << 32) | table slot
            emit_operand(body, function, param_count, env, layout, frame)?;
            box_cell::load_block(body);
            body.instruction(&WasmInstruction::I32Const(box_cell::CONTENT_OFFSET));
            body.instruction(&WasmInstruction::I32Add);
            body.instruction(&WasmInstruction::I64ExtendI32U);
            body.instruction(&WasmInstruction::I64Const(32));
            body.instruction(&WasmInstruction::I64Shl);
            let slot = *values
                .slots
                .get(&target.0)
                .ok_or("closure function has no table slot")?;
            body.instruction(&WasmInstruction::I64Const(i64::from(slot)));
            body.instruction(&WasmInstruction::I64Or);
            body.instruction(&WasmInstruction::LocalSet(
                output.ok_or("closure lacks output")?,
            ));
        }
        InstructionKind::Load { reference } => {
            emit_operand(body, function, param_count, reference, layout, frame)?;
            emit_load(body, reference_primitive(function, reference)?);
            body.instruction(&WasmInstruction::LocalSet(
                output.ok_or("load lacks output")?,
            ));
        }
        InstructionKind::ReplaceStringField {
            target,
            field,
            value,
        } => {
            match &function.locals[target.0 as usize].ty {
                Type::Struct(id) => {
                    let cell = array_cell_of(layout, Slot::Local(target.0))?;
                    let offset =
                        cell.offset + layout.structs[id.0 as usize].offsets[*field as usize];
                    let frame = frame.ok_or("struct local requires a frame")?;
                    if heap_locals.contains(target) {
                        release_string_at(body, frame, offset, heap_copy_index)?;
                    }
                    emit_array_copy(
                        body,
                        function,
                        param_count,
                        ArrayCell {
                            offset,
                            size: string_descriptor::SIZE,
                        },
                        value,
                        layout,
                        Some(frame),
                    )?;
                }
                Type::Reference {
                    access: memobits_ir::Access::Share,
                    inner,
                } => {
                    let Type::Struct(id) = inner.as_ref() else {
                        return Err(
                            "String field replacement requires a shared struct parameter".into(),
                        );
                    };
                    let offset = layout.structs[id.0 as usize].offsets[*field as usize];
                    let target_operand = Operand {
                        source: Source::Local(*target),
                        mode: memobits_ir::UseMode::Read,
                        span: instruction.span,
                    };
                    emit_operand(body, function, param_count, &target_operand, layout, frame)?;
                    body.instruction(&WasmInstruction::I32Const(offset as i32));
                    body.instruction(&WasmInstruction::I32Add);
                    if let Some(copy) = heap_copy_index {
                        string_descriptor::load_allocation(body);
                        body.instruction(&WasmInstruction::Call(copy + 1));
                    }
                    emit_operand(body, function, param_count, &target_operand, layout, frame)?;
                    body.instruction(&WasmInstruction::I32Const(offset as i32));
                    body.instruction(&WasmInstruction::I32Add);
                    emit_operand(body, function, param_count, value, layout, frame)?;
                    body.instruction(&WasmInstruction::I32Const(string_descriptor::SIZE as i32));
                    body.instruction(&WasmInstruction::MemoryCopy {
                        src_mem: 0,
                        dst_mem: 0,
                    });
                }
                _ => {
                    return Err(
                        "String field replacement target is not an owner or share parameter".into(),
                    );
                }
            }
            clear_moved_heap_source(
                body,
                function,
                param_count,
                value,
                layout,
                frame,
                type_definitions,
                cleanup_base,
                heap_locals,
            )?;
        }
        InstructionKind::SwapPlaces { left, right } => {
            let Type::Reference { inner, .. } = value_type(function, left)? else {
                return Err("swap operand is not a reference".into());
            };
            let size = if let Type::Primitive(kind) = inner.as_ref() {
                storage_layout(*kind)?.0
            } else {
                aggregate_bytes(&layout.structs, &inner)?
            };
            let mut offset = 0u32;
            while offset < size {
                let remaining = size - offset;
                let (width, load, store): (u32, WasmInstruction, WasmInstruction) =
                    if remaining >= 8 {
                        (
                            8,
                            WasmInstruction::I64Load(swap_arg(offset, 3)),
                            WasmInstruction::I64Store(swap_arg(offset, 3)),
                        )
                    } else if remaining >= 4 {
                        (
                            4,
                            WasmInstruction::I64Load32U(swap_arg(offset, 2)),
                            WasmInstruction::I64Store32(swap_arg(offset, 2)),
                        )
                    } else if remaining >= 2 {
                        (
                            2,
                            WasmInstruction::I64Load16U(swap_arg(offset, 1)),
                            WasmInstruction::I64Store16(swap_arg(offset, 1)),
                        )
                    } else {
                        (
                            1,
                            WasmInstruction::I64Load8U(swap_arg(offset, 0)),
                            WasmInstruction::I64Store8(swap_arg(offset, 0)),
                        )
                    };
                // scratch = *left; *left = *right; *right = scratch
                emit_operand(body, function, param_count, left, layout, frame)?;
                body.instruction(&load);
                body.instruction(&WasmInstruction::LocalSet(scratch64));
                emit_operand(body, function, param_count, left, layout, frame)?;
                emit_operand(body, function, param_count, right, layout, frame)?;
                body.instruction(&match width {
                    8 => WasmInstruction::I64Load(swap_arg(offset, 3)),
                    4 => WasmInstruction::I64Load32U(swap_arg(offset, 2)),
                    2 => WasmInstruction::I64Load16U(swap_arg(offset, 1)),
                    _ => WasmInstruction::I64Load8U(swap_arg(offset, 0)),
                });
                body.instruction(&store);
                emit_operand(body, function, param_count, right, layout, frame)?;
                body.instruction(&WasmInstruction::LocalGet(scratch64));
                body.instruction(&match width {
                    8 => WasmInstruction::I64Store(swap_arg(offset, 3)),
                    4 => WasmInstruction::I64Store32(swap_arg(offset, 2)),
                    2 => WasmInstruction::I64Store16(swap_arg(offset, 1)),
                    _ => WasmInstruction::I64Store8(swap_arg(offset, 0)),
                });
                offset += width;
            }
        }
        InstructionKind::Store { reference, value } => {
            if let Type::Reference { inner, .. } = value_type(function, reference)? {
                if is_aggregate(&inner) {
                    let list = matches!(inner.as_ref(), Type::List(_));
                    let boxed = matches!(inner.as_ref(), Type::Box(_));
                    let owns_heap = list || boxed || *inner == Type::String;
                    if owns_heap {
                        if let Some(copy) = heap_copy_index {
                            emit_operand(body, function, param_count, reference, layout, frame)?;
                            if list {
                                list_descriptor::load_allocation(body);
                            } else if boxed {
                                box_cell::load_block(body);
                            } else {
                                string_descriptor::load_allocation(body);
                            }
                            body.instruction(&WasmInstruction::Call(copy + 1));
                        }
                    }
                    // An error share can point at a descendant. Replace only the
                    // statically visible fields, keeping the object's identity.
                    let skip = match inner.as_ref() {
                        Type::Struct(id)
                            if layout.structs[id.0 as usize].error_identity.is_some() =>
                        {
                            entry_abi::ERROR_ID_BYTES
                        }
                        _ => 0,
                    };
                    for operand in [reference, value] {
                        emit_operand(body, function, param_count, operand, layout, frame)?;
                        if skip != 0 {
                            body.instruction(&WasmInstruction::I32Const(skip as i32));
                            body.instruction(&WasmInstruction::I32Add);
                        }
                    }
                    let size = aggregate_bytes(&layout.structs, &inner)? - skip;
                    body.instruction(&WasmInstruction::I32Const(size as i32));
                    body.instruction(&WasmInstruction::MemoryCopy {
                        src_mem: 0,
                        dst_mem: 0,
                    });
                    if owns_heap {
                        clear_moved_heap_source(
                            body,
                            function,
                            param_count,
                            value,
                            layout,
                            frame,
                            type_definitions,
                            cleanup_base,
                            heap_locals,
                        )?;
                    }
                    return Ok(());
                }
            }
            emit_operand(body, function, param_count, reference, layout, frame)?;
            emit_operand(body, function, param_count, value, layout, frame)?;
            emit_store(body, reference_primitive(function, reference)?);
        }
        InstructionKind::Assign {
            target,
            value,
            initialize,
        } => {
            if let Some(cell) = layout.arrays.get(&Slot::Local(target.0)).copied() {
                let list = matches!(
                    function.locals[target.0 as usize].ty,
                    Type::List(_) | Type::Box(_)
                );
                if !initialize && (list || heap_locals.contains(target)) {
                    // A self-move leaves the descriptor in the same slot.
                    if value.source == Source::Local(*target) {
                        return Ok(());
                    }
                    if list {
                        release_list_cell(
                            body,
                            type_definitions,
                            &layout.structs,
                            &function.locals[target.0 as usize].ty,
                            cell,
                            frame,
                            cleanup_base,
                            heap_copy_index,
                        )?;
                    } else {
                        emit_local_string_storage_cleanup(
                            body,
                            type_definitions,
                            &layout.structs,
                            &function.locals[target.0 as usize].ty,
                            frame.ok_or("aggregate local requires a frame")?,
                            cell.offset,
                            cleanup_base,
                            heap_copy_index,
                            true,
                        )?;
                    }
                }
                emit_array_copy(body, function, param_count, cell, value, layout, frame)?;
                clear_moved_heap_source(
                    body,
                    function,
                    param_count,
                    value,
                    layout,
                    frame,
                    type_definitions,
                    cleanup_base,
                    heap_locals,
                )?;
                return Ok(());
            }
            if let Some(slot) = layout.slots.get(&target.0) {
                emit_address(body, frame.ok_or("owner cell requires frame")?, slot.offset);
                emit_operand(body, function, param_count, value, layout, frame)?;
                emit_store(body, slot.ty);
            } else {
                emit_operand(body, function, param_count, value, layout, frame)?;
                body.instruction(&WasmInstruction::LocalSet(param_count + target.0));
            }
        }
        _ => unreachable!("dispatched by instruction family"),
    }
    Ok(())
}
