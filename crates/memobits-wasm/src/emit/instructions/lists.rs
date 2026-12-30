//! Instruction emission for lists.
use super::*;

/// Convert an element index or count on the stack to bytes. A byte
/// collection needs no conversion, even for a dynamic index.
pub(super) fn scale_index(body: &mut wasm_encoder::Function, width: u32) {
    if width != 1 {
        body.instructions().i32_const(width as i32).i32_mul();
    }
}

#[allow(unused_variables)]
pub(super) fn compile(
    ctx: &mut EmitCtx<'_>,
    instruction: &Instruction,
    output: Option<u32>,
    loop_latch: bool,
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
        heap_helpers,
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
    let heap_helpers = *heap_helpers;
    let utf8 = *utf8;
    let fmt = *fmt;
    match &instruction.kind {
        InstructionKind::ListPush { target, value } => {
            let list = receiver_type(&function.locals[target.0 as usize].ty);
            if let Type::Box(element) = list {
                // Fill an empty box: reserve its block, point the cell at it
                // and move the value in.
                let (width, _) = aggregate_layout(layout.structs, element)?;
                let receiver = Operand {
                    source: Source::Local(*target),
                    mode: memobits_ir::UseMode::Read,
                    span: instruction.span,
                };
                body.instructions()
                    .i32_const(width as i32)
                    .call(heap_helpers.ok_or("missing Box allocation helper")?.reserve)
                    .local_tee(cleanup_base)
                    .i32_eqz();
                trap_if(
                    body,
                    traps.site(instruction.span),
                    TrapReason::HeapAllocation,
                );
                emit_operand(body, function, param_count, &receiver, layout, frame)?;
                body.instruction(&WasmInstruction::LocalGet(cleanup_base));
                box_cell::store_block(body);
                body.instruction(&WasmInstruction::LocalGet(cleanup_base));
                body.instruction(&WasmInstruction::I32Const(box_cell::CONTENT_OFFSET));
                body.instruction(&WasmInstruction::I32Add);
                emit_operand(body, function, param_count, value, layout, frame)?;
                match element.as_ref() {
                    Type::Primitive(kind) => emit_store(body, *kind),
                    _ => {
                        copy_cell(body, width);
                        if type_has_string_storage(type_definitions, element) {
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
                    }
                }
                return Ok(());
            }
            let Type::List(element) = list else {
                return Err("List push target is not a List".into());
            };
            let (width, _) = aggregate_layout(layout.structs, element)?;
            let receiver = Operand {
                source: Source::Local(*target),
                mode: memobits_ir::UseMode::Read,
                span: instruction.span,
            };
            emit_operand(body, function, param_count, &receiver, layout, frame)?;
            let append = heap_helpers
                .and_then(|heap| heap.list_push)
                .ok_or("missing List allocation helper")?;
            if loop_latch
                && matches!(element.as_ref(), Type::Primitive(_))
                && width.is_power_of_two()
            {
                append_primitive(body, width, append, power_count, cleanup_base);
            } else {
                body.instructions().i32_const(width as i32).call(append);
            }
            body.instructions().local_tee(cleanup_base).i32_eqz();
            trap_if(
                body,
                traps.site(instruction.span),
                TrapReason::HeapAllocation,
            );
            // Bitwise move into the freshly reserved slot.
            body.instructions().local_get(cleanup_base);
            emit_operand(body, function, param_count, value, layout, frame)?;
            match element.as_ref() {
                Type::Primitive(kind) => emit_store(body, *kind),
                _ => {
                    copy_cell(body, width);
                    if type_has_string_storage(type_definitions, element) {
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
                }
            }
        }
        InstructionKind::EmptyList => {
            let value = instruction.output.ok_or("empty List lacks a value")?;
            let cell = array_cell_of(layout, Slot::Value(value.0))?;
            emit_address(body, frame.ok_or("List requires a frame")?, cell.offset);
            if matches!(function.values[value.0 as usize], Type::Box(_)) {
                box_cell::clear(body);
            } else {
                list_descriptor::initialize_empty(body);
            }
        }
        InstructionKind::ListClear { target } => {
            let receiver = Operand {
                source: Source::Local(*target),
                mode: memobits_ir::UseMode::Read,
                span: instruction.span,
            };
            let list = receiver_type(&function.locals[target.0 as usize].ty);
            let Type::List(element) = list else {
                return Err("List clear target is not a List".into());
            };
            if type_has_string_storage(type_definitions, element) {
                emit_operand(body, function, param_count, &receiver, layout, frame)?;
                body.instruction(&WasmInstruction::LocalSet(cleanup_base));
                emit_list_elements_cleanup(
                    body,
                    type_definitions,
                    layout.structs,
                    element,
                    cleanup_base,
                    0,
                    cleanup_base,
                    0,
                    heap_helpers,
                )?;
            }
            emit_operand(body, function, param_count, &receiver, layout, frame)?;
            body.instructions().i32_const(0);
            list_descriptor::store_length(body);
        }
        InstructionKind::ListReserve { target, additional } => {
            let list = receiver_type(&function.locals[target.0 as usize].ty);
            let Type::List(element) = list else {
                return Err("List reserve target is not a List".into());
            };
            let (width, _) = aggregate_layout(layout.structs, element)?;
            let receiver = Operand {
                source: Source::Local(*target),
                mode: memobits_ir::UseMode::Read,
                span: instruction.span,
            };
            emit_operand(body, function, param_count, &receiver, layout, frame)?;
            body.instruction(&WasmInstruction::I32Const(width as i32));
            emit_operand(body, function, param_count, additional, layout, frame)?;
            body.instructions()
                .call(
                    heap_helpers
                        .and_then(|heap| heap.list_reserve)
                        .ok_or("missing List reserve helper")?,
                )
                .i32_eqz();
            trap_if(
                body,
                traps.site(instruction.span),
                TrapReason::HeapAllocation,
            );
        }
        InstructionKind::ListTryReserve { target, additional } => {
            let list = receiver_type(&function.locals[target.0 as usize].ty);
            let Type::List(element) = list else {
                return Err("List try_reserve target is not a List".into());
            };
            let (width, _) = aggregate_layout(layout.structs, element)?;
            let receiver = Operand {
                source: Source::Local(*target),
                mode: memobits_ir::UseMode::Read,
                span: instruction.span,
            };
            emit_operand(body, function, param_count, &receiver, layout, frame)?;
            body.instruction(&WasmInstruction::I32Const(width as i32));
            emit_operand(body, function, param_count, additional, layout, frame)?;
            body.instructions()
                .call(
                    heap_helpers
                        .and_then(|heap| heap.list_reserve)
                        .ok_or("missing List reserve helper")?,
                )
                .local_set(output.ok_or("List try_reserve lacks output")?);
        }
        InstructionKind::ListShrink { target } => {
            let list = receiver_type(&function.locals[target.0 as usize].ty);
            let Type::List(element) = list else {
                return Err("List shrink target is not a List".into());
            };
            let (width, _) = aggregate_layout(layout.structs, element)?;
            let receiver = Operand {
                source: Source::Local(*target),
                mode: memobits_ir::UseMode::Read,
                span: instruction.span,
            };
            emit_operand(body, function, param_count, &receiver, layout, frame)?;
            body.instruction(&WasmInstruction::I32Const(width as i32));
            body.instructions()
                .call(
                    heap_helpers
                        .and_then(|heap| heap.list_shrink)
                        .ok_or("missing List shrink helper")?,
                )
                .i32_eqz();
            trap_if(
                body,
                traps.site(instruction.span),
                TrapReason::HeapAllocation,
            );
        }
        InstructionKind::ListPop { target } => {
            let frame = frame.ok_or("List pop requires a frame")?;
            let value = instruction.output.ok_or("List pop lacks an output")?;
            let scratch = output.ok_or("List pop lacks a scratch local")?;
            let (tag, payload) = scalar_option_offsets(layout, function, value)?;
            let receiver = Operand {
                source: Source::Local(*target),
                mode: memobits_ir::UseMode::Read,
                span: instruction.span,
            };
            let list = receiver_type(&function.locals[target.0 as usize].ty);
            if let Type::Box(element) = list {
                // Move the boxed value into the Option, release the block and
                // leave the cell empty.
                let (width, _) = aggregate_layout(layout.structs, element)?;
                emit_address(body, frame, tag);
                emit_operand(body, function, param_count, &receiver, layout, Some(frame))?;
                box_cell::load_block(body);
                body.instructions()
                    .local_tee(scratch)
                    .if_(BlockType::Result(ValType::I32));
                emit_address(body, frame, payload);
                body.instruction(&WasmInstruction::LocalGet(scratch));
                body.instruction(&WasmInstruction::I32Const(box_cell::CONTENT_OFFSET));
                body.instruction(&WasmInstruction::I32Add);
                match element.as_ref() {
                    Type::Primitive(kind) => {
                        emit_load(body, *kind);
                        emit_store(body, *kind);
                    }
                    _ => {
                        copy_cell(body, width);
                    }
                }
                body.instruction(&WasmInstruction::LocalGet(scratch));
                body.instruction(&WasmInstruction::Call(
                    heap_helpers.ok_or("missing Box release helper")?.release,
                ));
                emit_operand(body, function, param_count, &receiver, layout, Some(frame))?;
                box_cell::clear(body);
                body.instructions().i32_const(0).else_().i32_const(1).end();
                emit_store(body, Primitive::U8);
                return Ok(());
            }
            let Type::List(element) = list else {
                return Err("List pop target is not a List".into());
            };
            let (width, _) = aggregate_layout(layout.structs, element)?;
            emit_address(body, frame, tag);
            emit_operand(body, function, param_count, &receiver, layout, Some(frame))?;
            list_descriptor::load_length(body);
            body.instructions()
                .local_tee(scratch)
                .if_(BlockType::Result(ValType::I32));
            body.instructions()
                .local_get(scratch)
                .i32_const(1)
                .i32_sub()
                .local_set(scratch);
            // The last initialized index is within the checked extent from push.
            emit_address(body, frame, payload);
            emit_operand(body, function, param_count, &receiver, layout, Some(frame))?;
            list_descriptor::load_address(body);
            body.instructions().local_get(scratch);
            scale_index(body, width);
            body.instructions().i32_add();
            match element.as_ref() {
                Type::Primitive(kind) => {
                    emit_load(body, *kind);
                    emit_store(body, *kind);
                }
                _ => {
                    // The element moves bitwise into the Option payload; the
                    // shortened list no longer owns the vacated slot.
                    copy_cell(body, width);
                }
            }
            emit_operand(body, function, param_count, &receiver, layout, Some(frame))?;
            body.instructions().local_get(scratch);
            list_descriptor::store_length(body);
            body.instructions().i32_const(0).else_().i32_const(1).end();
            emit_store(body, Primitive::U8);
        }
        InstructionKind::ListRemove { target, index } => {
            let list = receiver_type(&function.locals[target.0 as usize].ty);
            let Type::List(element) = list else {
                return Err("List remove target is not a List".into());
            };
            let (width, _) = aggregate_layout(layout.structs, element)?;
            let receiver = Operand {
                source: Source::Local(*target),
                mode: memobits_ir::UseMode::Read,
                span: instruction.span,
            };
            // Save index in power_count and length in cleanup_base.
            emit_operand(body, function, param_count, index, layout, frame)?;
            body.instruction(&WasmInstruction::LocalTee(power_count));
            emit_operand(body, function, param_count, &receiver, layout, frame)?;
            list_descriptor::load_length(body);
            body.instructions().local_tee(cleanup_base).i32_ge_u();
            trap_if(
                body,
                traps.site(instruction.span),
                TrapReason::IndexOutOfBounds,
            );
            // Keep the descriptor and new length below the copy operands.
            // Commit the shorter length only after moving the payload and tail.
            emit_operand(body, function, param_count, &receiver, layout, frame)?;
            body.instructions()
                .local_get(cleanup_base)
                .i32_const(1)
                .i32_sub()
                .local_tee(cleanup_base);
            let slot = power_count;
            let tail = cleanup_base;
            body.instructions()
                .local_get(cleanup_base)
                .local_get(power_count)
                .i32_sub();
            scale_index(body, width);
            body.instructions().local_set(tail);
            emit_operand(body, function, param_count, &receiver, layout, frame)?;
            list_descriptor::load_address(body);
            body.instructions().local_get(power_count);
            scale_index(body, width);
            body.instructions().i32_add();
            match element.as_ref() {
                Type::Primitive(kind) => {
                    body.instructions().local_tee(slot);
                    emit_load(body, *kind);
                    body.instructions()
                        .local_set(output.ok_or("List remove lacks an output")?);
                }
                _ => {
                    body.instructions().local_set(slot);
                    let frame = frame.ok_or("List remove requires a frame")?;
                    let value = instruction.output.ok_or("List remove lacks an output")?;
                    let cell = array_cell_of(layout, Slot::Value(value.0))?;
                    emit_address(body, frame, cell.offset);
                    body.instructions().local_get(slot);
                    copy_cell(body, width);
                }
            }
            body.instructions()
                .local_get(tail)
                .if_(BlockType::Empty)
                .local_get(slot)
                .local_get(slot)
                .i32_const(width as i32)
                .i32_add()
                .local_get(tail)
                .memory_copy(0, 0)
                .end();
            list_descriptor::store_length(body);
        }
        InstructionKind::ListInsert {
            target,
            index,
            value,
        } => {
            let list = receiver_type(&function.locals[target.0 as usize].ty);
            let Type::List(element) = list else {
                return Err("List insert target is not a List".into());
            };
            let (width, _) = aggregate_layout(layout.structs, element)?;
            let receiver = Operand {
                source: Source::Local(*target),
                mode: memobits_ir::UseMode::Read,
                span: instruction.span,
            };
            // Check index <= old_len BEFORE growing the allocation.
            emit_operand(body, function, param_count, index, layout, frame)?;
            body.instruction(&WasmInstruction::LocalTee(power_count));
            emit_operand(body, function, param_count, &receiver, layout, frame)?;
            list_descriptor::load_length(body);
            body.instructions().local_tee(cleanup_base).i32_gt_u();
            trap_if(
                body,
                traps.site(instruction.span),
                TrapReason::IndexOutOfBounds,
            );
            // Compute a byte count, never a data pointer, before possible growth.
            let tail = cleanup_base;
            let slot = power_count;
            body.instructions()
                .local_get(cleanup_base)
                .local_get(power_count)
                .i32_sub();
            scale_index(body, width);
            body.instructions().local_set(tail);
            // Grow by one element slot (updates length to old_len + 1).
            emit_operand(body, function, param_count, &receiver, layout, frame)?;
            body.instructions()
                .i32_const(width as i32)
                .call(
                    heap_helpers
                        .and_then(|heap| heap.list_push)
                        .ok_or("missing List allocation helper")?,
                )
                .local_tee(slot)
                .i32_eqz();
            trap_if(
                body,
                traps.site(instruction.span),
                TrapReason::HeapAllocation,
            );
            // Append returns the new last slot, even if growth moved the block.
            // Subtract the initialized tail size to get the insertion point.
            body.instructions()
                .local_get(slot)
                .local_get(tail)
                .i32_sub()
                // Keep the insertion address below the optional tail copy.
                .local_tee(slot)
                .local_get(tail)
                .if_(BlockType::Empty)
                .local_get(slot)
                .i32_const(width as i32)
                .i32_add()
                .local_get(slot)
                .local_get(tail)
                .memory_copy(0, 0)
                .end();
            emit_operand(body, function, param_count, value, layout, frame)?;
            match element.as_ref() {
                Type::Primitive(kind) => emit_store(body, *kind),
                _ => {
                    copy_cell(body, width);
                    if type_has_string_storage(type_definitions, element) {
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
                }
            }
        }
        InstructionKind::ListGet { source, index }
        | InstructionKind::ListRead { source, index } => {
            let option_slots = if matches!(instruction.kind, InstructionKind::ListGet { .. }) {
                let frame = frame.ok_or("List get requires a frame")?;
                let value = instruction.output.ok_or("List get lacks an output")?;
                let (tag, payload) = scalar_option_offsets(layout, function, value)?;
                emit_address(body, frame, tag);
                Some((frame, payload))
            } else {
                None
            };
            let owner_type = receiver_type(value_type(function, source)?);
            let Type::List(element) = owner_type else {
                return Err("List element read source is not a List".into());
            };
            let Type::Primitive(element) = **element else {
                return Err("List get and read require a primitive element".into());
            };
            let (width, _) = storage_layout(element)?;
            emit_operand(body, function, param_count, index, layout, frame)?;
            emit_operand(body, function, param_count, source, layout, frame)?;
            list_descriptor::load_length(body);
            if let Some((frame, payload)) = option_slots {
                body.instructions()
                    .i32_lt_u()
                    .if_(BlockType::Result(ValType::I32));
                emit_address(body, frame, payload);
            } else {
                body.instructions().i32_ge_u();
                trap_if(
                    body,
                    traps.site(instruction.span),
                    TrapReason::IndexOutOfBounds,
                );
            }

            // An initialized index is within the checked extent from push.
            emit_operand(body, function, param_count, source, layout, frame)?;
            list_descriptor::load_address(body);
            emit_operand(body, function, param_count, index, layout, frame)?;
            scale_index(body, width);
            body.instructions().i32_add();
            emit_load(body, element);
            if option_slots.is_some() {
                emit_store(body, element);
                body.instructions().i32_const(0).else_().i32_const(1).end();
                emit_store(body, Primitive::U8);
            } else {
                body.instructions()
                    .local_set(output.ok_or("List read lacks an output")?);
            }
        }
        InstructionKind::CollectionSearch {
            source,
            value,
            return_index,
        } => {
            let output = output.ok_or("collection search lacks an output")?;
            let Type::Reference { inner, .. } = value_type(function, source)? else {
                return Err("collection search requires a collection reference".into());
            };
            let (element, length) = match inner.as_ref() {
                Type::Array { element, len } => {
                    let Type::Primitive(element) = **element else {
                        return Err("collection search requires primitive array elements".into());
                    };
                    (element, Some(*len))
                }
                Type::List(element) => {
                    let Type::Primitive(element) = **element else {
                        return Err("collection search requires primitive List elements".into());
                    };
                    (element, None)
                }
                _ => return Err("collection search requires an Array or List".into()),
            };
            let (width, _) = storage_layout(element)?;

            let option = if *return_index {
                let frame = frame.ok_or("index_of requires a frame")?;
                let value = instruction.output.ok_or("index_of lacks an output")?;
                let (tag, payload) = scalar_option_offsets(layout, function, value)?;
                emit_address(body, frame, tag);
                Some((frame, payload))
            } else {
                None
            };
            // Primitive comparisons cannot change the initialized extent.
            // Walk it by byte address, converting back to an index only on
            // a hit. An exclusive end at 2^32 wraps to zero, so compare for
            // equality before loading, including for an empty collection.
            let base = cleanup_base;
            let end = power_count;
            let cursor = output;
            emit_operand(body, function, param_count, source, layout, frame)?;
            if let Some(length) = length {
                body.instructions()
                    .local_tee(base)
                    .i32_const(length.wrapping_mul(width) as i32);
            } else {
                body.instructions().local_tee(base);
                list_descriptor::load_length(body);
                scale_index(body, width);
                body.instructions().local_get(base);
                list_descriptor::load_address(body);
                body.instructions().local_tee(base);
            }
            body.instructions()
                .i32_add()
                .local_set(end)
                .local_get(base)
                .local_set(cursor)
                .block(BlockType::Result(ValType::I32))
                .local_get(cursor)
                .local_get(end)
                .i32_ne()
                .if_(BlockType::Empty)
                .loop_(BlockType::Empty)
                .local_get(cursor);
            emit_load(body, element);
            emit_operand(body, function, param_count, value, layout, frame)?;
            body.instruction(&primitive_eq(element));
            body.instructions().if_(BlockType::Empty);
            if let Some((frame, payload)) = option {
                emit_address(body, frame, payload);
                body.instructions()
                    .local_get(cursor)
                    .local_get(base)
                    .i32_sub();
                if width != 1 {
                    debug_assert!(width.is_power_of_two());
                    body.instructions()
                        .i32_const(width.trailing_zeros() as i32)
                        .i32_shr_u();
                }
                emit_store(body, Primitive::U32);
            }
            body.instructions()
                .i32_const(i32::from(!*return_index))
                .br(3)
                .end()
                .local_get(cursor)
                .i32_const(width as i32)
                .i32_add()
                .local_tee(cursor)
                .local_get(end)
                .i32_ne()
                .br_if(0)
                .end()
                .end()
                .i32_const(i32::from(*return_index))
                .end();
            if *return_index {
                emit_store(body, Primitive::U8);
            } else {
                body.instructions().local_set(output);
            }
        }
        InstructionKind::ListLen { source } => {
            emit_operand(body, function, param_count, source, layout, frame)?;
            list_descriptor::load_length(body);
            body.instructions()
                .local_set(output.ok_or("List length lacks an output")?);
        }
        InstructionKind::ListCapacity { source } => {
            let list = receiver_type(value_type(function, source)?);
            let Type::List(element) = list else {
                return Err("List capacity source is not a List".into());
            };
            let (width, _) = aggregate_layout(layout.structs, element)?;
            emit_operand(body, function, param_count, source, layout, frame)?;
            list_descriptor::capacity(body, width, cleanup_base, string_heap::load_capacity);
            body.instructions()
                .local_set(output.ok_or("List capacity lacks an output")?);
        }
        _ => unreachable!("dispatched by instruction family"),
    }
    Ok(())
}

/// Stack: descriptor -> new slot or zero. The unsigned comparison proves
/// both length + 1 and the byte offset fit the existing allocation. A null
/// block has capacity zero. Growth, refusal and retry stay in the helper.
fn append_primitive(body: &mut WasmFunction, width: u32, append: u32, owner: u32, len: u32) {
    body.instructions().local_tee(owner);
    list_descriptor::capacity(body, width, len, string_heap::load_capacity);
    body.instructions().local_get(owner);
    list_descriptor::load_length(body);
    body.instructions()
        .local_tee(len)
        .i32_gt_u()
        .if_(BlockType::Result(ValType::I32))
        .local_get(owner)
        .local_get(len)
        .i32_const(1)
        .i32_add();
    list_descriptor::store_length(body);
    body.instructions().local_get(owner);
    list_descriptor::load_address(body);
    body.instructions().local_get(len);
    scale_index(body, width);
    body.instructions()
        .i32_add()
        .else_()
        .local_get(owner)
        .i32_const(width as i32)
        .call(append)
        .end();
}

#[test]
fn inline_append_checks_whole_slots_before_changing_length() {
    use wasm_encoder::{
        CodeSection, ExportKind, ExportSection, FunctionSection, MemorySection, MemoryType, Module,
        TypeSection,
    };
    let engine = wasmi::Engine::default();
    for width in [1, 2, 4, 8] {
        let mut module = Module::new();
        let mut types = TypeSection::new();
        types.ty().function([ValType::I32; 2], [ValType::I32]);
        types.ty().function([], [ValType::I32]);
        module.section(&types);
        module.section(FunctionSection::new().function(0).function(1));
        module.section(MemorySection::new().memory(MemoryType {
            minimum: 1,
            maximum: Some(1),
            memory64: false,
            shared: false,
            page_size_log2: None,
        }));
        module.section(
            ExportSection::new()
                .export("slot", ExportKind::Func, 1)
                .export("mem", ExportKind::Memory, 0),
        );
        // Model an allocation refusal. A fallback must see the original length.
        let mut refuse = WasmFunction::new([]);
        refuse.instructions().i32_const(0).end();
        let mut f = WasmFunction::new([(2, ValType::I32)]);
        f.instructions().i32_const(32);
        append_primitive(&mut f, width, 0, 0, 1);
        f.instructions().end();
        module.section(CodeSection::new().function(&refuse).function(&f));
        let wasm = wasmi::Module::new(&engine, &module.finish()[..]).unwrap();
        let mut store = wasmi::Store::new(&engine, ());
        let inst = wasmi::Linker::new(&engine)
            .instantiate_and_start(&mut store, &wasm)
            .unwrap();
        let slot = inst.get_typed_func::<(), u32>(&store, "slot").unwrap();
        let m = inst.get_memory(&store, "mem").unwrap();
        // Word zero is not a header, even if its contents look like capacity.
        m.write(&mut store, 0, &u32::MAX.to_le_bytes()).unwrap();
        assert_eq!(slot.call(&mut store, ()).unwrap(), 0);
        for (offset, value) in [(32, 72u32), (40, 64), (64, 3 * width - 1)] {
            m.write(&mut store, offset, &value.to_le_bytes()).unwrap();
        }
        assert_eq!(slot.call(&mut store, ()).unwrap(), 72);
        assert_eq!(slot.call(&mut store, ()).unwrap(), 72 + width);
        assert_eq!(slot.call(&mut store, ()).unwrap(), 0);
        assert_eq!(&m.data(&store)[36..40], &2u32.to_le_bytes());
        m.write(&mut store, 36, &u32::MAX.to_le_bytes()).unwrap();
        assert_eq!(slot.call(&mut store, ()).unwrap(), 0);
        assert_eq!(&m.data(&store)[36..40], &u32::MAX.to_le_bytes());
    }
}
