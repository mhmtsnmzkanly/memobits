//! Instruction emission for strings.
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
                heap_helpers,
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
                heap_helpers
                    .and_then(|heap| heap.copy)
                    .ok_or("missing String copy helper")?,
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
                heap_helpers
                    .and_then(|heap| heap.string_append)
                    .ok_or("missing String append helper")?,
            ));
            if let Some(success) = output {
                body.instructions().local_set(success);
            } else {
                body.instruction(&WasmInstruction::I32Eqz);
                trap_if(
                    body,
                    traps.site(instruction.span),
                    TrapReason::HeapAllocation,
                );
            }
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
            let Type::Array { len, .. } = **inner else {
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
                layout.structs,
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
                            .call(
                                heap_helpers
                                    .and_then(|heap| heap.copy)
                                    .ok_or("missing String copy helper")?,
                            )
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
            source,
            start,
            end,
            error,
            ..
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
                if error.is_some() {
                    body.instruction(&WasmInstruction::LocalTee(scratch64));
                }
                body.instruction(&WasmInstruction::I64Const(32));
                body.instruction(&WasmInstruction::I64ShrU);
                body.instruction(&WasmInstruction::I32WrapI64);
                body.instruction(&WasmInstruction::I32Eqz);
                body.instruction(&WasmInstruction::Else);
                if error.is_some() {
                    body.instruction(&WasmInstruction::I64Const(1i64 << 32));
                    body.instruction(&WasmInstruction::LocalSet(scratch64));
                }
                body.instruction(&WasmInstruction::I32Const(0));
                body.instruction(&WasmInstruction::End);
                if let Some(error) = error {
                    let Type::Reference { inner, .. } = value_type(function, error)? else {
                        return Err("checked view error must be a reference".into());
                    };
                    let Type::Struct(id) = **inner else {
                        return Err("checked view error must be Utf8Error".into());
                    };
                    let program = utf8.ok_or("missing UTF-8 validator")?.1;
                    let TypeDefKind::Struct { fields } = &program.types[id.0 as usize].kind else {
                        return Err("checked view error must be a struct".into());
                    };
                    let Type::Enum(option) = fields[1].ty else {
                        return Err("checked view error offset must be optional".into());
                    };
                    let layout_error = &layout.structs[id.0 as usize];
                    let option_layout = layout.structs[option.0 as usize]
                        .enum_layout
                        .as_ref()
                        .ok_or("checked view offset lacks enum layout")?;
                    // Preserve the boolean result on the stack while writing status.
                    emit_operand(body, function, param_count, error, layout, Some(frame))?;
                    body.instructions()
                        .i32_const(layout_error.offsets[0] as i32)
                        .i32_add()
                        .local_get(scratch64)
                        .i64_const(32)
                        .i64_shr_u()
                        .i32_wrap_i64();
                    emit_store(body, Primitive::U32);
                    emit_operand(body, function, param_count, error, layout, Some(frame))?;
                    body.instructions()
                        .i32_const(layout_error.offsets[1] as i32)
                        .i32_add()
                        .local_get(scratch64)
                        .i64_const(32)
                        .i64_shr_u()
                        .i32_wrap_i64()
                        .i32_const(1)
                        .i32_le_u();
                    emit_store(body, Primitive::U8);
                    emit_operand(body, function, param_count, error, layout, Some(frame))?;
                    body.instructions()
                        .i32_const(
                            (layout_error.offsets[1] + option_layout.variants[0].offsets[0]) as i32,
                        )
                        .i32_add()
                        .local_get(scratch64)
                        .i32_wrap_i64();
                    emit_store(body, Primitive::I32);
                }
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
                heap_helpers
                    .and_then(|heap| heap.copy)
                    .ok_or("missing String copy helper")?,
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
        _ => unreachable!("dispatched by instruction family"),
    }
    Ok(())
}
