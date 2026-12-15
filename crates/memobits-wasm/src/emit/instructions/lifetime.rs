//! Instruction emission for lifetime.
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
        _ => unreachable!("dispatched by instruction family"),
    }
    Ok(())
}
