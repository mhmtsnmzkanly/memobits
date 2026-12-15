//! Per-instruction emission.
use super::*;

#[allow(clippy::too_many_arguments)]
pub(crate) fn compile_instruction(
    body: &mut wasm_encoder::Function,
    instruction: &Instruction,
    function: &Function,
    param_count: u32,
    scratch64: u32,
    power_count: u32,
    search_scratch: u32,
    cleanup_base: u32,
    indices: &BTreeMap<u32, u32>,
    values: &FunctionValues,
    layout: &FrameLayout,
    frame: Option<FrameState>,
    strings: &BTreeMap<&str, u32>,
    heap_locals: &HashSet<LocalId>,
    type_definitions: &[TypeDef],
    heap_copy_index: Option<u32>,
    string_append_index: Option<u32>,
    list_reserve_index: Option<u32>,
    list_shrink_index: Option<u32>,
    utf8: Option<(u32, &Program)>,
    fmt: Option<u32>,
    traps: &mut Traps,
) -> Result<(), String> {
    let output = instruction
        .output
        .map(|id| value_local(function, param_count, id));
    match &instruction.kind {
        InstructionKind::Assert { condition } => {
            refresh_operand(body, function, param_count, condition, layout, frame)?;
            body.instruction(&WasmInstruction::LocalGet(operand_local(
                function,
                param_count,
                condition,
            )?));
            body.instruction(&WasmInstruction::I32Eqz);
            trap_if(
                body,
                traps.site(instruction.span),
                TrapReason::AssertionFailed,
            );
        }
        InstructionKind::DropLocal { value } => {
            let Source::Local(local) = value.source else {
                return Err("drop requires a local".into());
            };
            if matches!(
                function.locals[local.0 as usize].ty,
                Type::List(_) | Type::Box(_)
            ) {
                let cell = array_cell_of(layout, Slot::Local(local.0))?;
                release_list_cell(
                    body,
                    type_definitions,
                    &layout.structs,
                    &function.locals[local.0 as usize].ty,
                    cell,
                    frame,
                    cleanup_base,
                    heap_copy_index,
                )?;
            } else if heap_locals.contains(&local) {
                let cell = array_cell_of(layout, Slot::Local(local.0))?;
                emit_local_string_storage_cleanup(
                    body,
                    type_definitions,
                    &layout.structs,
                    &function.locals[local.0 as usize].ty,
                    frame.ok_or("aggregate local requires a frame")?,
                    cell.offset,
                    cleanup_base,
                    heap_copy_index,
                    true,
                )?;
            }
            // Lexical cleanup and reassignment still visit the slot.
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
        InstructionKind::EndStructLocal { local } => {
            if heap_locals.contains(local) {
                let cell = array_cell_of(layout, Slot::Local(local.0))?;
                emit_local_string_storage_cleanup(
                    body,
                    type_definitions,
                    &layout.structs,
                    &function.locals[local.0 as usize].ty,
                    frame.ok_or("aggregate local requires a frame")?,
                    cell.offset,
                    cleanup_base,
                    heap_copy_index,
                    true,
                )?;
            }
        }
        InstructionKind::EndStringLocal { local } => {
            if heap_locals.contains(local) {
                release_string_local(body, *local, layout, frame, heap_copy_index)?;
            }
        }
        InstructionKind::InitInterpolatedString { target, parts } => {
            interpolation::emit(
                body,
                instruction,
                function,
                param_count,
                scratch64,
                cleanup_base,
                layout,
                frame,
                strings,
                heap_copy_index,
                fmt,
                traps,
                *target,
                parts,
            )?;
        }
        InstructionKind::StringEquals { strings } => {
            // Equal lengths, then every byte in turn. The output local doubles
            // as the byte index; the block yields the final `bool`.
            let output = output.ok_or("string equality lacks an output")?;
            let [left, right] = strings;
            let load_length = |body: &mut WasmFunction, source: &Operand| {
                emit_operand(body, function, param_count, source, layout, frame)?;
                string_descriptor::load_length(body);
                Ok::<(), String>(())
            };
            let byte = |body: &mut WasmFunction, source: &Operand| {
                emit_operand(body, function, param_count, source, layout, frame)?;
                string_descriptor::load_address(body);
                body.instruction(&WasmInstruction::LocalGet(output));
                body.instruction(&WasmInstruction::I32Add);
                emit_load(body, Primitive::U8);
                Ok::<(), String>(())
            };
            body.instruction(&WasmInstruction::Block(BlockType::Result(ValType::I32)));
            body.instruction(&WasmInstruction::I32Const(0));
            load_length(body, left)?;
            load_length(body, right)?;
            body.instruction(&WasmInstruction::I32Ne);
            body.instruction(&WasmInstruction::BrIf(0));
            body.instruction(&WasmInstruction::Drop);
            body.instruction(&WasmInstruction::I32Const(0));
            body.instruction(&WasmInstruction::LocalSet(output));
            body.instruction(&WasmInstruction::Block(BlockType::Empty));
            body.instruction(&WasmInstruction::Loop(BlockType::Empty));
            body.instruction(&WasmInstruction::LocalGet(output));
            load_length(body, left)?;
            body.instruction(&WasmInstruction::I32GeU);
            body.instruction(&WasmInstruction::BrIf(1));
            byte(body, left)?;
            byte(body, right)?;
            body.instruction(&WasmInstruction::I32Ne);
            body.instruction(&WasmInstruction::If(BlockType::Empty));
            body.instruction(&WasmInstruction::I32Const(0));
            body.instruction(&WasmInstruction::Br(3));
            body.instruction(&WasmInstruction::End);
            body.instruction(&WasmInstruction::LocalGet(output));
            body.instruction(&WasmInstruction::I32Const(1));
            body.instruction(&WasmInstruction::I32Add);
            body.instruction(&WasmInstruction::LocalSet(output));
            body.instruction(&WasmInstruction::Br(0));
            body.instruction(&WasmInstruction::End);
            body.instruction(&WasmInstruction::End);
            body.instruction(&WasmInstruction::I32Const(1));
            body.instruction(&WasmInstruction::End);
            body.instruction(&WasmInstruction::LocalSet(output));
        }
        InstructionKind::InitConcatString { target, strings } => {
            for source in strings {
                emit_operand(body, function, param_count, source, layout, frame)?;
                string_descriptor::load_address(body);
                emit_operand(body, function, param_count, source, layout, frame)?;
                string_descriptor::load_length(body);
            }
            let cell = array_cell_of(layout, Slot::Local(target.0))?;
            emit_address(
                body,
                frame.ok_or("concat local requires a frame")?,
                cell.offset,
            );
            body.instruction(&WasmInstruction::Call(
                heap_copy_index.ok_or("missing String allocation helper")?,
            ));
            body.instruction(&WasmInstruction::I32Eqz);
            trap_if(
                body,
                traps.site(instruction.span),
                TrapReason::HeapAllocation,
            );
        }
        InstructionKind::AppendString { owner, suffix } => {
            emit_operand(body, function, param_count, owner, layout, frame)?;
            emit_operand(body, function, param_count, suffix, layout, frame)?;
            body.instruction(&WasmInstruction::Call(
                string_append_index.ok_or("missing String append helper")?,
            ));
            body.instruction(&WasmInstruction::I32Eqz);
            trap_if(
                body,
                traps.site(instruction.span),
                TrapReason::HeapAllocation,
            );
        }
        InstructionKind::Constant(Constant::String(text)) => {
            let value = instruction.output.ok_or("String literal lacks an output")?;
            let cell = array_cell_of(layout, Slot::Value(value.0))?;
            let frame = frame.ok_or("String literal requires a frame")?;
            let address = *strings
                .get(text.as_str())
                .ok_or("missing String literal data")?;
            emit_address(body, frame, cell.offset);
            body.instruction(&WasmInstruction::I32Const(address as i32));
            body.instruction(&WasmInstruction::I32Const(string_descriptor::SIZE as i32));
            body.instruction(&WasmInstruction::MemoryCopy {
                src_mem: 0,
                dst_mem: 0,
            });
        }
        InstructionKind::Constant(Constant::Function(target)) => {
            let output = output.ok_or("function value lacks an output")?;
            let slot = values
                .slots
                .get(&target.0)
                .ok_or("function value has no table slot")?;
            // Low word: table slot. High word: environment (none).
            body.instruction(&WasmInstruction::I64Const(i64::from(*slot)));
            body.instruction(&WasmInstruction::LocalSet(output));
        }
        InstructionKind::Constant(constant) => {
            let output = output.ok_or("constant lacks an output")?;
            emit_constant(
                body,
                constant,
                function.values[instruction.output.unwrap().0 as usize].clone(),
            )?;
            body.instruction(&WasmInstruction::LocalSet(output));
        }
        InstructionKind::Capture(operand) => {
            let output = output.ok_or("capture lacks an output")?;
            if let Ok(cell) = array_cell_of(layout, Slot::Value(instruction.output.unwrap().0)) {
                emit_array_copy(body, function, param_count, cell, operand, layout, frame)?;
                // A validated heap capture stages the outgoing return value.
                // Lexical cleanup must see the original binding as moved.
                clear_moved_heap_source(
                    body,
                    function,
                    param_count,
                    operand,
                    layout,
                    frame,
                    type_definitions,
                    cleanup_base,
                    heap_locals,
                )?;
                return Ok(());
            }
            emit_operand(body, function, param_count, operand, layout, frame)?;
            body.instruction(&WasmInstruction::LocalSet(output));
        }
        InstructionKind::ValidateUtf8 {
            source,
            length,
            construct_string,
        } => {
            let (validator, program) = utf8.ok_or("missing UTF-8 validator")?;
            let frame = frame.ok_or("UTF-8 result requires a frame")?;
            let Type::Reference { inner, .. } = value_type(function, source)? else {
                return Err("UTF-8 input must be a reference".into());
            };
            let Type::Array { len, .. } = *inner else {
                return Err("UTF-8 input must refer to an array".into());
            };
            emit_operand(body, function, param_count, source, layout, Some(frame))?;
            emit_operand(body, function, param_count, length, layout, Some(frame))?;
            body.instructions()
                .i32_const(len as i32)
                .call(validator)
                .local_set(scratch64);
            let result = instruction
                .output
                .ok_or("UTF-8 validation lacks a result")?;
            let cell = array_cell_of(layout, Slot::Value(result.0))?;
            let success = if *construct_string {
                Type::String
            } else {
                Type::Primitive(Primitive::I32)
            };
            utf8::write_outcome(
                body,
                program,
                &layout.structs,
                (frame, cell.offset),
                (&function.values[result.0 as usize], &success),
                scratch64,
                |body, destination| {
                    if *construct_string {
                        // Validation accepted this exact prefix. The read loan
                        // keeps the same bytes live through both leaf helpers.
                        emit_operand(body, function, param_count, source, layout, Some(frame))?;
                        emit_operand(body, function, param_count, length, layout, Some(frame))?;
                        body.instructions().i32_const(0).i32_const(0);
                        emit_address(body, frame, destination);
                        body.instructions()
                            .call(heap_copy_index.ok_or("missing String allocation helper")?)
                            .i32_eqz();
                        trap_if(
                            body,
                            traps.site(instruction.span),
                            TrapReason::HeapAllocation,
                        );
                    } else {
                        utf8::emit_word(body, frame, destination, scratch64);
                    }
                    Ok(())
                },
            )?;
        }
        InstructionKind::EndListLocal { local } => {
            let cell = array_cell_of(layout, Slot::Local(local.0))?;
            release_list_cell(
                body,
                type_definitions,
                &layout.structs,
                &function.locals[local.0 as usize].ty,
                cell,
                frame,
                cleanup_base,
                heap_copy_index,
            )?;
        }
        InstructionKind::ListPush { target, value } => {
            let list = match &function.locals[target.0 as usize].ty {
                Type::Reference { inner, .. } => inner.as_ref(),
                owner => owner,
            };
            if let Type::Box(element) = list {
                // Fill an empty box: reserve its block, point the cell at it
                // and move the value in.
                let (width, _) = aggregate_layout(&layout.structs, element)?;
                let receiver = Operand {
                    source: Source::Local(*target),
                    mode: memobits_ir::UseMode::Read,
                    span: instruction.span,
                };
                body.instructions()
                    .i32_const(width as i32)
                    .call(heap_copy_index.ok_or("missing Box allocation helper")? + 2)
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
                        body.instruction(&WasmInstruction::I32Const(width as i32));
                        body.instruction(&WasmInstruction::MemoryCopy {
                            src_mem: 0,
                            dst_mem: 0,
                        });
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
            let (width, _) = aggregate_layout(&layout.structs, element)?;
            let receiver = Operand {
                source: Source::Local(*target),
                mode: memobits_ir::UseMode::Read,
                span: instruction.span,
            };
            emit_operand(body, function, param_count, &receiver, layout, frame)?;
            body.instructions()
                .i32_const(width as i32)
                .call(heap_copy_index.ok_or("missing List allocation helper")? + 3)
                .local_tee(cleanup_base)
                .i32_eqz();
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
                    body.instruction(&WasmInstruction::I32Const(width as i32));
                    body.instruction(&WasmInstruction::MemoryCopy {
                        src_mem: 0,
                        dst_mem: 0,
                    });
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
            let list = match &function.locals[target.0 as usize].ty {
                Type::Reference { inner, .. } => inner.as_ref(),
                owner => owner,
            };
            let Type::List(element) = list else {
                return Err("List clear target is not a List".into());
            };
            if type_has_string_storage(type_definitions, element) {
                emit_operand(body, function, param_count, &receiver, layout, frame)?;
                body.instruction(&WasmInstruction::LocalSet(cleanup_base));
                emit_list_elements_cleanup(
                    body,
                    type_definitions,
                    &layout.structs,
                    element,
                    cleanup_base,
                    0,
                    cleanup_base,
                    0,
                    heap_copy_index,
                )?;
            }
            emit_operand(body, function, param_count, &receiver, layout, frame)?;
            body.instructions().i32_const(0);
            list_descriptor::store_length(body);
        }
        InstructionKind::ListReserve { target, additional } => {
            let list = match &function.locals[target.0 as usize].ty {
                Type::Reference { inner, .. } => inner.as_ref(),
                owner => owner,
            };
            let Type::List(element) = list else {
                return Err("List reserve target is not a List".into());
            };
            let (width, _) = aggregate_layout(&layout.structs, element)?;
            let receiver = Operand {
                source: Source::Local(*target),
                mode: memobits_ir::UseMode::Read,
                span: instruction.span,
            };
            emit_operand(body, function, param_count, &receiver, layout, frame)?;
            body.instruction(&WasmInstruction::I32Const(width as i32));
            emit_operand(body, function, param_count, additional, layout, frame)?;
            body.instructions()
                .call(list_reserve_index.ok_or("missing List reserve helper")?)
                .i32_eqz();
            trap_if(
                body,
                traps.site(instruction.span),
                TrapReason::HeapAllocation,
            );
        }
        InstructionKind::ListTryReserve { target, additional } => {
            let list = match &function.locals[target.0 as usize].ty {
                Type::Reference { inner, .. } => inner.as_ref(),
                owner => owner,
            };
            let Type::List(element) = list else {
                return Err("List try_reserve target is not a List".into());
            };
            let (width, _) = aggregate_layout(&layout.structs, element)?;
            let receiver = Operand {
                source: Source::Local(*target),
                mode: memobits_ir::UseMode::Read,
                span: instruction.span,
            };
            emit_operand(body, function, param_count, &receiver, layout, frame)?;
            body.instruction(&WasmInstruction::I32Const(width as i32));
            emit_operand(body, function, param_count, additional, layout, frame)?;
            body.instructions()
                .call(list_reserve_index.ok_or("missing List reserve helper")?)
                .local_set(output.ok_or("List try_reserve lacks output")?);
        }
        InstructionKind::ListShrink { target } => {
            let list = match &function.locals[target.0 as usize].ty {
                Type::Reference { inner, .. } => inner.as_ref(),
                owner => owner,
            };
            let Type::List(element) = list else {
                return Err("List shrink target is not a List".into());
            };
            let (width, _) = aggregate_layout(&layout.structs, element)?;
            let receiver = Operand {
                source: Source::Local(*target),
                mode: memobits_ir::UseMode::Read,
                span: instruction.span,
            };
            emit_operand(body, function, param_count, &receiver, layout, frame)?;
            body.instruction(&WasmInstruction::I32Const(width as i32));
            body.instructions()
                .call(list_shrink_index.ok_or("missing List shrink helper")?)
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
            let owner = &function.locals[target.0 as usize].ty;
            let list = match owner {
                Type::Reference { inner, .. } => inner.as_ref(),
                owner => owner,
            };
            if let Type::Box(element) = list {
                // Move the boxed value into the Option, release the block and
                // leave the cell empty.
                let (width, _) = aggregate_layout(&layout.structs, element)?;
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
                        body.instruction(&WasmInstruction::I32Const(width as i32));
                        body.instruction(&WasmInstruction::MemoryCopy {
                            src_mem: 0,
                            dst_mem: 0,
                        });
                    }
                }
                body.instruction(&WasmInstruction::LocalGet(scratch));
                body.instruction(&WasmInstruction::Call(
                    heap_copy_index.ok_or("missing Box release helper")? + 1,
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
            let (width, _) = aggregate_layout(&layout.structs, element)?;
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
            body.instructions()
                .local_get(scratch)
                .i32_const(width as i32)
                .i32_mul()
                .i32_add();
            match element.as_ref() {
                Type::Primitive(kind) => {
                    emit_load(body, *kind);
                    emit_store(body, *kind);
                }
                _ => {
                    // The element moves bitwise into the Option payload; the
                    // shortened list no longer owns the vacated slot.
                    body.instruction(&WasmInstruction::I32Const(width as i32));
                    body.instruction(&WasmInstruction::MemoryCopy {
                        src_mem: 0,
                        dst_mem: 0,
                    });
                }
            }
            emit_operand(body, function, param_count, &receiver, layout, Some(frame))?;
            body.instructions().local_get(scratch);
            list_descriptor::store_length(body);
            body.instructions().i32_const(0).else_().i32_const(1).end();
            emit_store(body, Primitive::U8);
        }
        InstructionKind::ListRemove { target, index } => {
            let list = match &function.locals[target.0 as usize].ty {
                Type::Reference { inner, .. } => inner.as_ref(),
                owner => owner,
            };
            let Type::List(element) = list else {
                return Err("List remove target is not a List".into());
            };
            let (width, _) = aggregate_layout(&layout.structs, element)?;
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
            // Copy the removed element out before shifting the tail left.
            match element.as_ref() {
                Type::Primitive(kind) => {
                    emit_operand(body, function, param_count, &receiver, layout, frame)?;
                    list_descriptor::load_address(body);
                    body.instructions()
                        .local_get(power_count)
                        .i32_const(width as i32)
                        .i32_mul()
                        .i32_add();
                    emit_load(body, *kind);
                    body.instructions()
                        .local_set(output.ok_or("List remove lacks an output")?);
                }
                _ => {
                    let frame = frame.ok_or("List remove requires a frame")?;
                    let value = instruction.output.ok_or("List remove lacks an output")?;
                    let cell = array_cell_of(layout, Slot::Value(value.0))?;
                    emit_address(body, frame, cell.offset);
                    emit_operand(body, function, param_count, &receiver, layout, Some(frame))?;
                    list_descriptor::load_address(body);
                    body.instructions()
                        .local_get(power_count)
                        .i32_const(width as i32)
                        .i32_mul()
                        .i32_add()
                        .i32_const(width as i32)
                        .memory_copy(0, 0);
                }
            }
            // Shift [index + 1 .. len) left by one element when removing before the end.
            body.instructions()
                .local_get(cleanup_base)
                .i32_const(1)
                .i32_sub()
                .local_tee(cleanup_base)
                .local_get(power_count)
                .i32_sub()
                .if_(BlockType::Empty);
            emit_operand(body, function, param_count, &receiver, layout, frame)?;
            list_descriptor::load_address(body);
            body.instructions()
                .local_get(power_count)
                .i32_const(width as i32)
                .i32_mul()
                .i32_add();
            emit_operand(body, function, param_count, &receiver, layout, frame)?;
            list_descriptor::load_address(body);
            body.instructions()
                .local_get(power_count)
                .i32_const(1)
                .i32_add()
                .i32_const(width as i32)
                .i32_mul()
                .i32_add()
                .local_get(cleanup_base)
                .local_get(power_count)
                .i32_sub()
                .i32_const(width as i32)
                .i32_mul()
                .memory_copy(0, 0)
                .end();
            emit_operand(body, function, param_count, &receiver, layout, frame)?;
            body.instructions().local_get(cleanup_base);
            list_descriptor::store_length(body);
        }
        InstructionKind::ListInsert {
            target,
            index,
            value,
        } => {
            let list = match &function.locals[target.0 as usize].ty {
                Type::Reference { inner, .. } => inner.as_ref(),
                owner => owner,
            };
            let Type::List(element) = list else {
                return Err("List insert target is not a List".into());
            };
            let (width, _) = aggregate_layout(&layout.structs, element)?;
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
            // Grow by one element slot (updates length to old_len + 1).
            emit_operand(body, function, param_count, &receiver, layout, frame)?;
            body.instructions()
                .i32_const(width as i32)
                .call(heap_copy_index.ok_or("missing List allocation helper")? + 3)
                .i32_eqz();
            trap_if(
                body,
                traps.site(instruction.span),
                TrapReason::HeapAllocation,
            );
            // Shift [index .. old_len) right by one element using overlap-safe memory.copy.
            body.instructions()
                .local_get(cleanup_base)
                .local_get(power_count)
                .i32_sub()
                .if_(BlockType::Empty);
            emit_operand(body, function, param_count, &receiver, layout, frame)?;
            list_descriptor::load_address(body);
            body.instructions()
                .local_get(power_count)
                .i32_const(1)
                .i32_add()
                .i32_const(width as i32)
                .i32_mul()
                .i32_add();
            emit_operand(body, function, param_count, &receiver, layout, frame)?;
            list_descriptor::load_address(body);
            body.instructions()
                .local_get(power_count)
                .i32_const(width as i32)
                .i32_mul()
                .i32_add()
                .local_get(cleanup_base)
                .local_get(power_count)
                .i32_sub()
                .i32_const(width as i32)
                .i32_mul()
                .memory_copy(0, 0)
                .end();
            // Store the inserted element at data + index * width.
            emit_operand(body, function, param_count, &receiver, layout, frame)?;
            list_descriptor::load_address(body);
            body.instructions()
                .local_get(power_count)
                .i32_const(width as i32)
                .i32_mul()
                .i32_add();
            emit_operand(body, function, param_count, value, layout, frame)?;
            match element.as_ref() {
                Type::Primitive(kind) => emit_store(body, *kind),
                _ => {
                    body.instruction(&WasmInstruction::I32Const(width as i32));
                    body.instruction(&WasmInstruction::MemoryCopy {
                        src_mem: 0,
                        dst_mem: 0,
                    });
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
            let source_type = value_type(function, source)?;
            let owner_type = match &source_type {
                Type::Reference { inner, .. } => inner.as_ref(),
                owner => owner,
            };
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
            body.instructions()
                .i32_const(width as i32)
                .i32_mul()
                .i32_add();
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
            let (element, length) = match *inner {
                Type::Array { element, len } => {
                    let Type::Primitive(element) = *element else {
                        return Err("collection search requires primitive array elements".into());
                    };
                    (element, Some(len))
                }
                Type::List(element) => {
                    let Type::Primitive(element) = *element else {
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
            // Use the result local as the index. The loop returns a Bool or
            // an Option tag (0 for Some, 1 for None).
            body.instructions()
                .i32_const(0)
                .local_set(output)
                .block(BlockType::Result(ValType::I32))
                .loop_(BlockType::Empty)
                .local_get(output);
            if let Some(length) = length {
                body.instructions().i32_const(length as i32);
            } else {
                emit_operand(body, function, param_count, source, layout, frame)?;
                list_descriptor::load_length(body);
            }
            body.instructions()
                .i32_ge_u()
                .if_(BlockType::Empty)
                .i32_const(i32::from(*return_index))
                .br(2)
                .end();

            // Only indices below the initialized length reach a payload load.
            emit_operand(body, function, param_count, source, layout, frame)?;
            if length.is_none() {
                list_descriptor::load_address(body);
            }
            body.instructions()
                .local_get(output)
                .i32_const(width as i32)
                .i32_mul()
                .i32_add();
            emit_load(body, element);
            emit_operand(body, function, param_count, value, layout, frame)?;
            body.instruction(&primitive_eq(element));
            body.instructions().if_(BlockType::Empty);
            if let Some((frame, payload)) = option {
                emit_address(body, frame, payload);
                body.instructions().local_get(output);
                emit_store(body, Primitive::U32);
            }
            body.instructions()
                .i32_const(i32::from(!*return_index))
                .br(2)
                .end()
                .local_get(output)
                .i32_const(1)
                .i32_add()
                .local_set(output)
                .br(0)
                .end()
                .unreachable()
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
            let list = match &value_type(function, source)? {
                Type::Reference { inner, .. } => inner.as_ref().clone(),
                owner => owner.clone(),
            };
            let Type::List(element) = list else {
                return Err("List capacity source is not a List".into());
            };
            let (width, _) = aggregate_layout(&layout.structs, &element)?;
            emit_operand(body, function, param_count, source, layout, frame)?;
            list_descriptor::capacity(body, width, cleanup_base, string_heap::load_capacity);
            body.instructions()
                .local_set(output.ok_or("List capacity lacks an output")?);
        }
        InstructionKind::StringLen { source } => {
            emit_operand(body, function, param_count, source, layout, frame)?;
            string_descriptor::load_length(body);
            body.instruction(&WasmInstruction::LocalSet(
                output.ok_or("StringLen lacks an output")?,
            ));
        }
        InstructionKind::StringSearch {
            source,
            needle,
            start,
            mode,
        } => {
            const NO_MATCH: i32 = -1;
            const INVALID_START: i32 = -2;
            let output = output.ok_or("StringSearch lacks an output")?;
            let source_len = search_scratch;
            let needle_len = search_scratch + 1;
            let inner = search_scratch + 2;
            // The result local is the candidate byte offset. The dedicated
            // locals keep the candidate and needle length alive across the
            // nested comparison loop.
            emit_operand(body, function, param_count, needle, layout, frame)?;
            string_descriptor::load_length(body);
            body.instruction(&WasmInstruction::LocalSet(needle_len));
            emit_operand(body, function, param_count, source, layout, frame)?;
            string_descriptor::load_length(body);
            body.instruction(&WasmInstruction::LocalSet(source_len));
            body.instruction(&WasmInstruction::Block(BlockType::Result(ValType::I32)));
            if *mode == StringSearchMode::SplitNext {
                let start = start.as_ref().ok_or("split_next lacks start")?;
                emit_operand(body, function, param_count, start, layout, frame)?;
                body.instruction(&WasmInstruction::LocalSet(output));
                emit_string_boundary_test(
                    body,
                    function,
                    param_count,
                    source,
                    start,
                    inner,
                    layout,
                    frame.ok_or("split_next requires frame")?,
                )?;
                body.instruction(&WasmInstruction::I32Eqz);
                body.instruction(&WasmInstruction::If(BlockType::Empty));
                body.instruction(&WasmInstruction::I32Const(INVALID_START));
                body.instruction(&WasmInstruction::Br(1));
                body.instruction(&WasmInstruction::End);
                body.instruction(&WasmInstruction::LocalGet(needle_len));
                body.instruction(&WasmInstruction::I32Eqz);
                body.instruction(&WasmInstruction::If(BlockType::Empty));
                body.instruction(&WasmInstruction::I32Const(NO_MATCH));
                body.instruction(&WasmInstruction::Br(1));
                body.instruction(&WasmInstruction::End);
            } else {
                body.instruction(&WasmInstruction::I32Const(0));
                body.instruction(&WasmInstruction::LocalSet(output));
            }
            body.instruction(&WasmInstruction::Loop(BlockType::Empty));
            body.instruction(&WasmInstruction::LocalGet(needle_len));
            body.instruction(&WasmInstruction::LocalGet(source_len));
            body.instruction(&WasmInstruction::I32GtU);
            body.instruction(&WasmInstruction::If(BlockType::Empty));
            body.instruction(&WasmInstruction::I32Const(NO_MATCH));
            body.instruction(&WasmInstruction::Br(2));
            body.instruction(&WasmInstruction::End);
            if *mode == StringSearchMode::Suffix {
                // The needle fits. Compare at the last possible byte offset.
                body.instruction(&WasmInstruction::LocalGet(source_len));
                body.instruction(&WasmInstruction::LocalGet(needle_len));
                body.instruction(&WasmInstruction::I32Sub);
                body.instruction(&WasmInstruction::LocalSet(output));
            } else {
                body.instruction(&WasmInstruction::LocalGet(output));
                body.instruction(&WasmInstruction::LocalGet(source_len));
                body.instruction(&WasmInstruction::LocalGet(needle_len));
                body.instruction(&WasmInstruction::I32Sub);
                body.instruction(&WasmInstruction::I32GtU);
                body.instruction(&WasmInstruction::If(BlockType::Empty));
                body.instruction(&WasmInstruction::I32Const(NO_MATCH));
                body.instruction(&WasmInstruction::Br(2));
                body.instruction(&WasmInstruction::End);
            }
            body.instruction(&WasmInstruction::I32Const(0));
            body.instruction(&WasmInstruction::LocalSet(inner));
            body.instruction(&WasmInstruction::Block(BlockType::Empty));
            body.instruction(&WasmInstruction::Loop(BlockType::Empty));
            body.instruction(&WasmInstruction::LocalGet(inner));
            body.instruction(&WasmInstruction::LocalGet(needle_len));
            body.instruction(&WasmInstruction::I32GeU);
            body.instruction(&WasmInstruction::BrIf(1));
            emit_string_byte_at_local(
                body,
                function,
                param_count,
                source,
                output,
                inner,
                layout,
                frame,
            )?;
            emit_string_byte_at_local(
                body,
                function,
                param_count,
                needle,
                u32::MAX,
                inner,
                layout,
                frame,
            )?;
            body.instruction(&WasmInstruction::I32Ne);
            body.instruction(&WasmInstruction::BrIf(1));
            body.instruction(&WasmInstruction::LocalGet(inner));
            body.instruction(&WasmInstruction::I32Const(1));
            body.instruction(&WasmInstruction::I32Add);
            body.instruction(&WasmInstruction::LocalSet(inner));
            body.instruction(&WasmInstruction::Br(0));
            body.instruction(&WasmInstruction::End);
            body.instruction(&WasmInstruction::End);
            body.instruction(&WasmInstruction::LocalGet(inner));
            body.instruction(&WasmInstruction::LocalGet(needle_len));
            body.instruction(&WasmInstruction::I32Eq);
            body.instruction(&WasmInstruction::If(BlockType::Empty));
            body.instruction(&WasmInstruction::LocalGet(output));
            body.instruction(&WasmInstruction::Br(2));
            body.instruction(&WasmInstruction::End);
            if matches!(mode, StringSearchMode::Find | StringSearchMode::SplitNext) {
                body.instruction(&WasmInstruction::LocalGet(output));
                body.instruction(&WasmInstruction::I32Const(1));
                body.instruction(&WasmInstruction::I32Add);
                body.instruction(&WasmInstruction::LocalSet(output));
                body.instruction(&WasmInstruction::Br(0));
            } else {
                body.instruction(&WasmInstruction::I32Const(NO_MATCH));
                body.instruction(&WasmInstruction::Br(1));
            }
            body.instruction(&WasmInstruction::End);
            // Every path exits the result block through a branch carrying an
            // i32; the loop's syntactic fallthrough is unreachable.
            body.instruction(&WasmInstruction::Unreachable);
            body.instruction(&WasmInstruction::End);
            body.instruction(&WasmInstruction::LocalSet(output));
            if *mode == StringSearchMode::Find {
                let frame = frame.ok_or("String find requires a frame")?;
                let value = instruction.output.ok_or("String find lacks an output")?;
                let (tag, payload) = scalar_option_offsets(layout, function, value)?;
                emit_address(body, frame, payload);
                body.instruction(&WasmInstruction::LocalGet(output));
                emit_store(body, Primitive::U32);
                emit_address(body, frame, tag);
                body.instruction(&WasmInstruction::LocalGet(output));
                body.instruction(&WasmInstruction::I32Const(NO_MATCH));
                body.instruction(&WasmInstruction::I32Eq);
                emit_store(body, Primitive::U8);
            } else if *mode == StringSearchMode::SplitNext {
                let frame = frame.ok_or("split_next requires a frame")?;
                let value = instruction.output.ok_or("split_next lacks output")?;
                let (tag, payload) = scalar_option_offsets(layout, function, value)?;
                let Type::Enum(option_id) = function.values[value.0 as usize] else {
                    return Err("split_next output is not optional".into());
                };
                let TypeDefKind::Enum { variants } = &type_definitions[option_id.0 as usize].kind
                else {
                    return Err("split_next option is not an enum".into());
                };
                let Some(Type::Struct(tuple_id)) =
                    variants.first().and_then(|variant| variant.payload.first())
                else {
                    return Err("split_next payload is not a tuple".into());
                };
                let tuple = layout
                    .structs
                    .get(tuple_id.0 as usize)
                    .ok_or("missing split_next tuple layout")?;
                if tuple.offsets.len() != 3 {
                    return Err("split_next tuple has wrong arity".into());
                }
                body.instruction(&WasmInstruction::LocalGet(output));
                body.instruction(&WasmInstruction::LocalSet(inner));
                // A non-match describes the remaining suffix; a match describes
                // the field before it and advances past the delimiter.
                body.instruction(&WasmInstruction::LocalGet(output));
                body.instruction(&WasmInstruction::I32Const(NO_MATCH));
                body.instruction(&WasmInstruction::I32Eq);
                body.instruction(&WasmInstruction::If(BlockType::Empty));
                body.instruction(&WasmInstruction::LocalGet(source_len));
                body.instruction(&WasmInstruction::LocalSet(output));
                body.instruction(&WasmInstruction::End);
                body.instruction(&WasmInstruction::LocalGet(output));
                body.instruction(&WasmInstruction::I32Const(INVALID_START));
                body.instruction(&WasmInstruction::I32Eq);
                body.instruction(&WasmInstruction::If(BlockType::Empty));
                emit_address(body, frame, tag);
                body.instruction(&WasmInstruction::I32Const(1));
                emit_store(body, Primitive::U8);
                body.instruction(&WasmInstruction::Else);
                emit_address(body, frame, payload + tuple.offsets[0]);
                body.instruction(&WasmInstruction::LocalGet(output));
                emit_store(body, Primitive::U32);
                emit_address(body, frame, payload + tuple.offsets[1]);
                body.instruction(&WasmInstruction::LocalGet(inner));
                body.instruction(&WasmInstruction::I32Const(NO_MATCH));
                body.instruction(&WasmInstruction::I32Eq);
                body.instruction(&WasmInstruction::If(BlockType::Result(ValType::I32)));
                body.instruction(&WasmInstruction::LocalGet(source_len));
                body.instruction(&WasmInstruction::Else);
                body.instruction(&WasmInstruction::LocalGet(inner));
                body.instruction(&WasmInstruction::LocalGet(needle_len));
                body.instruction(&WasmInstruction::I32Add);
                body.instruction(&WasmInstruction::End);
                emit_store(body, Primitive::U32);
                emit_address(body, frame, payload + tuple.offsets[2]);
                body.instruction(&WasmInstruction::LocalGet(inner));
                body.instruction(&WasmInstruction::I32Const(NO_MATCH));
                body.instruction(&WasmInstruction::I32Ne);
                emit_store(body, Primitive::U8);
                emit_address(body, frame, tag);
                body.instruction(&WasmInstruction::I32Const(0));
                emit_store(body, Primitive::U8);
                body.instruction(&WasmInstruction::End);
            } else {
                body.instruction(&WasmInstruction::LocalGet(output));
                body.instruction(&WasmInstruction::I32Const(NO_MATCH));
                body.instruction(&WasmInstruction::I32Ne);
                body.instruction(&WasmInstruction::LocalSet(output));
            }
        }
        InstructionKind::StringIsCharBoundary { source, offset } => {
            let output = output.ok_or("StringIsCharBoundary lacks an output")?;
            emit_operand(body, function, param_count, source, layout, frame)?;
            string_descriptor::load_length(body);
            body.instruction(&WasmInstruction::LocalSet(output));
            emit_operand(body, function, param_count, offset, layout, frame)?;
            body.instruction(&WasmInstruction::LocalGet(output));
            body.instruction(&WasmInstruction::I32LtU);
            body.instruction(&WasmInstruction::If(BlockType::Result(ValType::I32)));
            // Only offsets strictly below the byte length can reach the byte load.
            emit_string_byte(body, function, param_count, source, offset, layout, frame)?;
            body.instruction(&WasmInstruction::I32Const(0xc0));
            body.instruction(&WasmInstruction::I32And);
            body.instruction(&WasmInstruction::I32Const(0x80));
            body.instruction(&WasmInstruction::I32Ne);
            body.instruction(&WasmInstruction::Else);
            emit_operand(body, function, param_count, offset, layout, frame)?;
            body.instruction(&WasmInstruction::LocalGet(output));
            body.instruction(&WasmInstruction::I32Eq);
            body.instruction(&WasmInstruction::End);
            body.instruction(&WasmInstruction::LocalSet(output));
        }
        InstructionKind::StringScalarRead {
            source,
            offset,
            width,
        } => {
            let output = output.ok_or("String scalar read lacks an output")?;
            if *width {
                // Width from the lead byte of a validated scalar start.
                emit_string_byte(body, function, param_count, source, offset, layout, frame)?;
                body.instruction(&WasmInstruction::LocalSet(output));
                body.instruction(&WasmInstruction::I32Const(1));
                for limit in [0xc0, 0xe0, 0xf0] {
                    body.instruction(&WasmInstruction::LocalGet(output));
                    body.instruction(&WasmInstruction::I32Const(limit));
                    body.instruction(&WasmInstruction::I32GeU);
                    body.instruction(&WasmInstruction::I32Add);
                }
            } else {
                emit_string_scalar(
                    body,
                    function,
                    param_count,
                    source,
                    offset,
                    layout,
                    frame,
                    output,
                )?;
            }
            body.instruction(&WasmInstruction::LocalSet(output));
        }
        InstructionKind::StringNextScalar { source, offset } => {
            let output = output.ok_or("next_scalar lacks output")?;
            let value = instruction.output.ok_or("next_scalar lacks value")?;
            let (tag, payload) = scalar_option_offsets(layout, function, value)?;
            let Type::Enum(option_id) = function.values[value.0 as usize] else {
                return Err("next_scalar output must be optional tuple".into());
            };
            let TypeDefKind::Enum { variants } = &type_definitions[option_id.0 as usize].kind
            else {
                return Err("next_scalar output type is not an enum".into());
            };
            let Some(Type::Struct(tuple_id)) = variants.first().and_then(|v| v.payload.first())
            else {
                return Err("next_scalar payload must be a tuple".into());
            };
            let tuple = layout
                .structs
                .get(tuple_id.0 as usize)
                .ok_or("missing next_scalar tuple layout")?;
            let scalar_field = *tuple.offsets.first().ok_or("missing scalar tuple field")?;
            let next_field = *tuple
                .offsets
                .get(1)
                .ok_or("missing next offset tuple field")?;
            let frame = frame.ok_or("next_scalar requires frame")?;
            // Invalid/end offsets select None before any byte is read.
            emit_operand(body, function, param_count, offset, layout, Some(frame))?;
            emit_operand(body, function, param_count, source, layout, Some(frame))?;
            string_descriptor::load_length(body);
            body.instruction(&WasmInstruction::I32LtU);
            body.instruction(&WasmInstruction::If(BlockType::Result(ValType::I32)));
            emit_string_byte(
                body,
                function,
                param_count,
                source,
                offset,
                layout,
                Some(frame),
            )?;
            body.instruction(&WasmInstruction::I32Const(0xc0));
            body.instruction(&WasmInstruction::I32And);
            body.instruction(&WasmInstruction::I32Const(0x80));
            body.instruction(&WasmInstruction::I32Ne);
            body.instruction(&WasmInstruction::Else);
            body.instruction(&WasmInstruction::I32Const(0));
            body.instruction(&WasmInstruction::End);
            body.instruction(&WasmInstruction::If(BlockType::Empty));
            emit_string_scalar(
                body,
                function,
                param_count,
                source,
                offset,
                layout,
                Some(frame),
                output,
            )?;
            body.instruction(&WasmInstruction::I64ExtendI32U);
            body.instruction(&WasmInstruction::LocalSet(scratch64));
            // Width is 1 + the number of thresholds (0xc0, 0xe0, 0xf0) met.
            emit_string_byte(
                body,
                function,
                param_count,
                source,
                offset,
                layout,
                Some(frame),
            )?;
            body.instruction(&WasmInstruction::LocalSet(output));
            body.instruction(&WasmInstruction::I32Const(1));
            for limit in [0xc0, 0xe0, 0xf0] {
                body.instruction(&WasmInstruction::LocalGet(output));
                body.instruction(&WasmInstruction::I32Const(limit));
                body.instruction(&WasmInstruction::I32GeU);
                body.instruction(&WasmInstruction::I32Add);
            }
            body.instruction(&WasmInstruction::LocalSet(output));
            emit_address(body, frame, payload + scalar_field);
            body.instruction(&WasmInstruction::LocalGet(scratch64));
            body.instruction(&WasmInstruction::I32WrapI64);
            emit_store(body, Primitive::U32);
            emit_address(body, frame, payload + next_field);
            emit_operand(body, function, param_count, offset, layout, Some(frame))?;
            body.instruction(&WasmInstruction::LocalGet(output));
            body.instruction(&WasmInstruction::I32Add);
            emit_store(body, Primitive::U32);
            emit_address(body, frame, tag);
            body.instruction(&WasmInstruction::I32Const(0));
            emit_store(body, Primitive::U8);
            body.instruction(&WasmInstruction::Else);
            emit_address(body, frame, tag);
            body.instruction(&WasmInstruction::I32Const(1));
            emit_store(body, Primitive::U8);
            body.instruction(&WasmInstruction::End);
        }
        InstructionKind::StringView {
            source, start, end, ..
        } => {
            let output = output.ok_or("String view lacks output")?;
            let value = instruction.output.ok_or("String view lacks result")?;
            let (tag, payload) = scalar_option_offsets(layout, function, value)?;
            let frame = frame.ok_or("String view requires frame")?;
            let descriptor = *layout
                .views
                .get(&value.0)
                .ok_or("String view lacks frame descriptor")?;
            let buffer = byte_buffer_length(function, source);
            if let Some(len) = buffer {
                // A byte-array source has no descriptor and no UTF-8 guarantee:
                // check `start <= end <= len`, then validate `[start, end)`.
                let (validator, _) = utf8.ok_or("missing UTF-8 validator")?;
                emit_operand(body, function, param_count, start, layout, Some(frame))?;
                emit_operand(body, function, param_count, end, layout, Some(frame))?;
                body.instruction(&WasmInstruction::I32LeU);
                emit_operand(body, function, param_count, end, layout, Some(frame))?;
                body.instruction(&WasmInstruction::I32Const(len as i32));
                body.instruction(&WasmInstruction::I32LeU);
                body.instruction(&WasmInstruction::I32And);
                body.instruction(&WasmInstruction::If(BlockType::Result(ValType::I32)));
                emit_operand(body, function, param_count, source, layout, Some(frame))?;
                emit_operand(body, function, param_count, start, layout, Some(frame))?;
                body.instruction(&WasmInstruction::I32Add);
                emit_operand(body, function, param_count, end, layout, Some(frame))?;
                emit_operand(body, function, param_count, start, layout, Some(frame))?;
                body.instruction(&WasmInstruction::I32Sub);
                body.instruction(&WasmInstruction::I32Const(len as i32));
                emit_operand(body, function, param_count, start, layout, Some(frame))?;
                body.instruction(&WasmInstruction::I32Sub);
                body.instruction(&WasmInstruction::Call(validator));
                body.instruction(&WasmInstruction::I64Const(32));
                body.instruction(&WasmInstruction::I64ShrU);
                body.instruction(&WasmInstruction::I32WrapI64);
                body.instruction(&WasmInstruction::I32Eqz);
                body.instruction(&WasmInstruction::Else);
                body.instruction(&WasmInstruction::I32Const(0));
                body.instruction(&WasmInstruction::End);
            } else {
                // Validate the range and both UTF-8 boundaries before constructing
                // a descriptor. Invalid ranges select None without touching bytes.
                emit_string_range_test(
                    body,
                    function,
                    param_count,
                    source,
                    start,
                    end,
                    output,
                    layout,
                    frame,
                )?;
            }
            body.instruction(&WasmInstruction::LocalSet(output));
            body.instruction(&WasmInstruction::LocalGet(output));
            body.instruction(&WasmInstruction::If(BlockType::Empty));
            emit_address(body, frame, descriptor);
            emit_operand(body, function, param_count, source, layout, Some(frame))?;
            if buffer.is_none() {
                string_descriptor::load_address(body);
            }
            emit_operand(body, function, param_count, start, layout, Some(frame))?;
            body.instruction(&WasmInstruction::I32Add);
            string_descriptor::store_address(body);
            emit_address(body, frame, descriptor);
            emit_operand(body, function, param_count, end, layout, Some(frame))?;
            emit_operand(body, function, param_count, start, layout, Some(frame))?;
            body.instruction(&WasmInstruction::I32Sub);
            string_descriptor::store_length(body);
            emit_address(body, frame, descriptor);
            body.instruction(&WasmInstruction::I32Const(0));
            string_descriptor::store_allocation(body);
            emit_address(body, frame, payload);
            emit_address(body, frame, descriptor);
            emit_store(body, Primitive::U32);
            emit_address(body, frame, tag);
            body.instruction(&WasmInstruction::I32Const(0));
            emit_store(body, Primitive::U8);
            body.instruction(&WasmInstruction::Else);
            emit_address(body, frame, tag);
            body.instruction(&WasmInstruction::I32Const(1));
            emit_store(body, Primitive::U8);
            body.instruction(&WasmInstruction::End);
        }
        InstructionKind::StringSlice { source, start, end } => {
            let output = output.ok_or("String slice lacks output")?;
            let value = instruction.output.ok_or("String slice lacks result")?;
            let (tag, payload) = scalar_option_offsets(layout, function, value)?;
            let frame = frame.ok_or("String slice requires frame")?;
            // Validate the full range and both UTF-8 boundaries before reading
            // bytes or allocating. This also handles start/end beyond length.
            emit_string_range_test(
                body,
                function,
                param_count,
                source,
                start,
                end,
                output,
                layout,
                frame,
            )?;
            body.instruction(&WasmInstruction::LocalSet(output));
            body.instruction(&WasmInstruction::LocalGet(output));
            body.instruction(&WasmInstruction::If(BlockType::Empty));
            emit_operand(body, function, param_count, source, layout, Some(frame))?;
            string_descriptor::load_address(body);
            emit_operand(body, function, param_count, start, layout, Some(frame))?;
            body.instruction(&WasmInstruction::I32Add);
            emit_operand(body, function, param_count, end, layout, Some(frame))?;
            emit_operand(body, function, param_count, start, layout, Some(frame))?;
            body.instruction(&WasmInstruction::I32Sub);
            body.instruction(&WasmInstruction::I32Const(0));
            body.instruction(&WasmInstruction::I32Const(0));
            emit_address(body, frame, payload);
            body.instruction(&WasmInstruction::Call(
                heap_copy_index.ok_or("missing String allocation helper")?,
            ));
            body.instruction(&WasmInstruction::I32Eqz);
            trap_if(
                body,
                traps.site(instruction.span),
                TrapReason::HeapAllocation,
            );
            emit_address(body, frame, tag);
            body.instruction(&WasmInstruction::I32Const(0));
            emit_store(body, Primitive::U8);
            body.instruction(&WasmInstruction::Else);
            emit_address(body, frame, tag);
            body.instruction(&WasmInstruction::I32Const(1));
            emit_store(body, Primitive::U8);
            body.instruction(&WasmInstruction::End);
        }
        InstructionKind::StringByteAt { source, offset }
        | InstructionKind::StringScalarAt { source, offset } => {
            let scalar = matches!(&instruction.kind, InstructionKind::StringScalarAt { .. });
            let output = output.ok_or("String read lacks an output")?;
            let value = instruction.output.ok_or("String read lacks an output")?;
            let (tag, payload) = scalar_option_offsets(layout, function, value)?;
            let frame = frame.ok_or("String read requires a frame")?;

            emit_operand(body, function, param_count, offset, layout, Some(frame))?;
            emit_operand(body, function, param_count, source, layout, Some(frame))?;
            string_descriptor::load_length(body);
            body.instruction(&WasmInstruction::I32LtU);
            body.instruction(&WasmInstruction::If(BlockType::Result(ValType::I32)));
            let payload_type = if scalar {
                // Aggregate operands use the frame cell. Their otherwise unused
                // Wasm local can hold the lead byte and then the decoded scalar.
                emit_string_scalar(
                    body,
                    function,
                    param_count,
                    source,
                    offset,
                    layout,
                    Some(frame),
                    output,
                )?;
                Primitive::U32
            } else {
                emit_string_byte(
                    body,
                    function,
                    param_count,
                    source,
                    offset,
                    layout,
                    Some(frame),
                )?;
                Primitive::U8
            };
            body.instruction(&WasmInstruction::Else);
            body.instruction(&WasmInstruction::I32Const(-1));
            body.instruction(&WasmInstruction::End);
            body.instruction(&WasmInstruction::LocalSet(output));

            emit_address(body, frame, tag);
            body.instruction(&WasmInstruction::LocalGet(output));
            body.instruction(&WasmInstruction::I32Const(-1));
            body.instruction(&WasmInstruction::I32Ne);
            body.instruction(&WasmInstruction::If(BlockType::Result(ValType::I32)));
            emit_address(body, frame, payload);
            body.instruction(&WasmInstruction::LocalGet(output));
            emit_store(body, payload_type);
            body.instruction(&WasmInstruction::I32Const(0)); // Some
            body.instruction(&WasmInstruction::Else);
            body.instruction(&WasmInstruction::I32Const(1)); // None
            body.instruction(&WasmInstruction::End);
            // Both Option types have two variants and therefore a one-byte tag.
            emit_store(body, Primitive::U8);
        }
        InstructionKind::CharFromU32 { value: operand } => {
            let value = instruction.output.ok_or("char::from_u32 lacks an output")?;
            let (tag, payload) = scalar_option_offsets(layout, function, value)?;
            let frame = frame.ok_or("char::from_u32 requires a frame")?;
            emit_address(body, frame, tag);
            memobits_core::intrinsics::emit_char_validity(body, |body| {
                emit_operand(body, function, param_count, operand, layout, Some(frame))
            })?;
            body.instruction(&WasmInstruction::If(BlockType::Result(ValType::I32)));
            emit_address(body, frame, payload);
            emit_operand(body, function, param_count, operand, layout, Some(frame))?;
            emit_store(body, Primitive::Char);
            body.instruction(&WasmInstruction::I32Const(0)); // Some
            body.instruction(&WasmInstruction::Else);
            body.instruction(&WasmInstruction::I32Const(1)); // None
            body.instruction(&WasmInstruction::End);
            emit_store(body, Primitive::U8);
        }
        InstructionKind::Copy { source } => {
            if let Some(value) = instruction.output {
                if matches!(function.values.get(value.0 as usize), Some(Type::Enum(_))) {
                    // A payload-free enum is copied byte for byte into its own cell.
                    let cell = array_cell_of(layout, Slot::Value(value.0))?;
                    return emit_array_copy(
                        body,
                        function,
                        param_count,
                        cell,
                        source,
                        layout,
                        frame,
                    );
                }
            }
            let output = output.ok_or("copy lacks an output")?;
            emit_operand(body, function, param_count, source, layout, frame)?;
            body.instruction(&WasmInstruction::LocalSet(output));
        }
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
        InstructionKind::ElementAddr { base, index, .. } => {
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
        InstructionKind::Call { callee, arguments } => {
            let target = match callee.source {
                Source::Function(target) => Some(target),
                _ => None,
            };
            let indirect_type = if target.is_none() {
                let id = instruction.output.ok_or("call lacks an output")?;
                let type_index = *values
                    .calls
                    .get(&id.0)
                    .ok_or("indirect call has no recorded signature")?;
                // Reject a function value outside the table before calling.
                emit_operand(body, function, param_count, callee, layout, frame)?;
                body.instruction(&WasmInstruction::I32WrapI64);
                body.instruction(&WasmInstruction::I32Const(1));
                body.instruction(&WasmInstruction::I32Sub);
                body.instruction(&WasmInstruction::I32Const(values.slots.len() as i32));
                body.instruction(&WasmInstruction::I32GeU);
                trap_if(
                    body,
                    traps.site(instruction.span),
                    TrapReason::InvalidFunction,
                );
                Some(type_index)
            } else {
                None
            };
            for argument in arguments {
                emit_operand(body, function, param_count, argument, layout, frame)?;
            }
            if indirect_type.is_some() {
                // The environment pointer is the high word of the function value.
                emit_operand(body, function, param_count, callee, layout, frame)?;
                body.instruction(&WasmInstruction::I64Const(32));
                body.instruction(&WasmInstruction::I64ShrU);
                body.instruction(&WasmInstruction::I32WrapI64);
            }
            let value = output.ok_or("call lacks an output")?;
            let id = instruction.output.unwrap();
            let aggregate = is_aggregate(&function.values[id.0 as usize]);
            if aggregate {
                // Struct-return: the callee writes its result into this call's
                // own value cell in the caller's frame (never into a dead
                // callee frame), passed as the hidden trailing pointer.
                let cell = array_cell_of(layout, Slot::Value(id.0))?;
                emit_address(body, frame.ok_or("array cell requires frame")?, cell.offset);
            }
            if values.borrowed_result_calls.contains(&id.0) {
                let descriptor = *layout
                    .returned_views
                    .get(&id.0)
                    .ok_or("borrowed call result lacks caller-owned descriptor storage")?;
                emit_address(
                    body,
                    frame.ok_or("borrowed call result requires frame")?,
                    descriptor,
                );
            }
            match (target, indirect_type) {
                (Some(target), _) => {
                    body.instruction(&WasmInstruction::Call(indices[&target.0]));
                }
                (None, Some(type_index)) => {
                    emit_operand(body, function, param_count, callee, layout, frame)?;
                    body.instruction(&WasmInstruction::I32WrapI64);
                    body.instruction(&WasmInstruction::CallIndirect {
                        type_index,
                        table_index: 0,
                    });
                }
                (None, None) => unreachable!("indirect call type recorded above"),
            }
            for argument in arguments {
                clear_moved_heap_source(
                    body,
                    function,
                    param_count,
                    argument,
                    layout,
                    frame,
                    type_definitions,
                    cleanup_base,
                    heap_locals,
                )?;
            }
            if aggregate {
                return Ok(());
            }
            // The Program's function table is available only to the caller; a
            // Unit call leaves no Wasm stack result and receives an internal zero.
            // Determine Unit from the value's recorded type.
            if matches!(
                function.values[id.0 as usize],
                Type::Primitive(Primitive::Unit)
            ) {
                body.instruction(&WasmInstruction::I32Const(0));
            }
            body.instruction(&WasmInstruction::LocalSet(value));
        }
        InstructionKind::Unary { op, operand } => {
            let output = output.ok_or("unary operation lacks an output")?;
            let ty = value_type(function, operand)?;
            refresh_operand(body, function, param_count, operand, layout, frame)?;
            let site = if matches!(op, UnaryOp::Negate | UnaryOp::Absolute) && is_integer(&ty) {
                traps.site(instruction.span)
            } else {
                traps.site(None)
            };
            emit_unary(
                body,
                *op,
                operand_local(function, param_count, operand)?,
                &ty,
                output,
                site,
            )?;
        }
        InstructionKind::Cast {
            value,
            source,
            target,
        } => {
            emit_operand(body, function, param_count, value, layout, frame)?;
            emit_numeric_cast(body, *source, *target)?;
            body.instruction(&WasmInstruction::LocalSet(
                output.ok_or("cast lacks output")?,
            ));
        }
        InstructionKind::Binary { op, left, right } => {
            let output = output.ok_or("binary operation lacks an output")?;
            let ty = value_type(function, left)?;
            refresh_operand(body, function, param_count, left, layout, frame)?;
            refresh_operand(body, function, param_count, right, layout, frame)?;
            if numerics::is_checked(*op) {
                let Type::Primitive(kind) = &ty else {
                    return Err("checked integer operations require primitive operands".into());
                };
                numerics::emit_checked(
                    body,
                    *op,
                    operand_local(function, param_count, left)?,
                    operand_local(function, param_count, right)?,
                    *kind,
                    output,
                    scratch64,
                    function,
                    instruction
                        .output
                        .ok_or("checked operation lacks an output")?,
                    layout,
                    frame,
                )?;
                return Ok(());
            }
            let checked = matches!(
                op,
                BinaryOp::Add
                    | BinaryOp::Subtract
                    | BinaryOp::Multiply
                    | BinaryOp::Divide
                    | BinaryOp::Remainder
                    | BinaryOp::ShiftLeft
                    | BinaryOp::ShiftRight
                    | BinaryOp::Power
            ) && is_integer(&ty);
            let site = traps.site(if checked { instruction.span } else { None });
            emit_binary(
                body,
                *op,
                operand_local(function, param_count, left)?,
                operand_local(function, param_count, right)?,
                &ty,
                output,
                scratch64,
                power_count,
                site,
            )?;
        }
    }
    Ok(())
}
