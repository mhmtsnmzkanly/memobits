//! Instruction emission for scalar.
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
        InstructionKind::Constant(Constant::Bytes(bytes)) => {
            let output = output.ok_or("Embedded bytes lack an output")?;
            let address = *strings.get(&bytes[..]).ok_or("Missing embedded bytes")?;
            body.instruction(&WasmInstruction::I32Const(address as i32));
            body.instruction(&WasmInstruction::LocalSet(output));
        }
        InstructionKind::Constant(Constant::String(text)) => {
            let value = instruction.output.ok_or("String literal lacks an output")?;
            let cell = array_cell_of(layout, Slot::Value(value.0))?;
            let frame = frame.ok_or("String literal requires a frame")?;
            let address = *strings
                .get(text.as_bytes())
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
        _ => unreachable!("dispatched by instruction family"),
    }
    Ok(())
}
