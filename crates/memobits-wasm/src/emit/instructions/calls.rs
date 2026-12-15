//! Instruction emission for calls.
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
        _ => unreachable!("dispatched by instruction family"),
    }
    Ok(())
}
