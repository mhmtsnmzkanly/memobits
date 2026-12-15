//! Block terminators and control-flow edges.
use super::*;

pub(crate) fn compile_terminator(
    body: &mut wasm_encoder::Function,
    terminator: &TerminatorKind,
    function: &Function,
    pc: u32,
    param_count: u32,
    frame: Option<FrameState>,
    layout: &FrameLayout,
    types: &[TypeDef],
) -> Result<(), String> {
    match terminator {
        TerminatorKind::Goto(edge) => {
            emit_edge(
                body,
                function,
                edge.target,
                &edge.arguments,
                pc,
                param_count,
                layout,
                frame,
            )?;
            body.instruction(&WasmInstruction::Br(1));
        }
        TerminatorKind::Branch {
            condition,
            then_edge,
            else_edge,
        } => {
            emit_operand(body, function, param_count, condition, layout, frame)?;
            body.instruction(&WasmInstruction::If(BlockType::Empty));
            emit_edge(
                body,
                function,
                then_edge.target,
                &then_edge.arguments,
                pc,
                param_count,
                layout,
                frame,
            )?;
            body.instruction(&WasmInstruction::Br(2));
            body.instruction(&WasmInstruction::Else);
            emit_edge(
                body,
                function,
                else_edge.target,
                &else_edge.arguments,
                pc,
                param_count,
                layout,
                frame,
            )?;
            body.instruction(&WasmInstruction::Br(2));
            body.instruction(&WasmInstruction::End);
        }
        TerminatorKind::Switch {
            tag,
            targets,
            default,
            ..
        } => {
            // A compare chain over the tag: each listed variant tests the tag
            // and takes its edge; the default (or, when every variant is
            // listed and there is no default, the last target) is the fallthrough.
            let (tested, fallthrough) = match default {
                Some(edge) => (&targets[..], edge),
                None => {
                    let (last, rest) = targets
                        .split_last()
                        .ok_or("switch has neither targets nor a default")?;
                    (rest, &last.1)
                }
            };
            for (variant, edge) in tested {
                emit_operand(body, function, param_count, tag, layout, frame)?;
                body.instruction(&WasmInstruction::I32Const(*variant as i32));
                body.instruction(&WasmInstruction::I32Eq);
                body.instruction(&WasmInstruction::If(BlockType::Empty));
                emit_edge(
                    body,
                    function,
                    edge.target,
                    &edge.arguments,
                    pc,
                    param_count,
                    layout,
                    frame,
                )?;
                body.instruction(&WasmInstruction::Br(2));
                body.instruction(&WasmInstruction::End);
            }
            emit_edge(
                body,
                function,
                fallthrough.target,
                &fallthrough.arguments,
                pc,
                param_count,
                layout,
                frame,
            )?;
            body.instruction(&WasmInstruction::Br(1));
        }
        TerminatorKind::Return(value) => {
            if let Some(value) = value {
                let ty = value_type(function, value)?;
                if is_aggregate(&ty) {
                    if function.signature.borrowed_result_source.is_some() {
                        let paths = borrowed_string_option_paths(types, layout, &ty)?;
                        let view_parameter = param_count - 1;
                        for (ordinal, path) in paths.iter().enumerate() {
                            // Follow Some payloads to this borrowed String leaf.
                            // A None at any level has no descriptor to re-home.
                            for (base, tag_size, expected_tag, _) in path {
                                emit_operand(body, function, param_count, value, layout, frame)?;
                                if *base != 0 {
                                    body.instruction(&WasmInstruction::I32Const(*base as i32));
                                    body.instruction(&WasmInstruction::I32Add);
                                }
                                let memarg = MemArg {
                                    offset: 0,
                                    align: tag_size.trailing_zeros(),
                                    target: wasm_encoder::MemArgTarget::Memory(0),
                                    ordering: None,
                                };
                                match tag_size {
                                    1 => body.instruction(&WasmInstruction::I32Load8U(memarg)),
                                    2 => body.instruction(&WasmInstruction::I32Load16U(memarg)),
                                    4 => body.instruction(&WasmInstruction::I32Load(memarg)),
                                    _ => return Err("invalid Option tag size".into()),
                                };
                                if *expected_tag == 0 {
                                    body.instruction(&WasmInstruction::I32Eqz);
                                } else {
                                    body.instruction(&WasmInstruction::I32Const(
                                        *expected_tag as i32,
                                    ));
                                    body.instruction(&WasmInstruction::I32Ne);
                                }
                                body.instruction(&WasmInstruction::If(BlockType::Empty));
                            }
                            let (leaf_base, _, _, leaf_payload) =
                                path.last().ok_or("borrowed result Option chain is empty")?;
                            let leaf_offset = leaf_base
                                .checked_add(*leaf_payload)
                                .ok_or(STRUCT_LAYOUT_OVERFLOW)?;
                            body.instruction(&WasmInstruction::LocalGet(view_parameter));
                            if ordinal != 0 {
                                body.instruction(&WasmInstruction::I32Const(
                                    (ordinal as u32 * string_descriptor::SIZE) as i32,
                                ));
                                body.instruction(&WasmInstruction::I32Add);
                            }
                            emit_operand(body, function, param_count, value, layout, frame)?;
                            if leaf_offset != 0 {
                                body.instruction(&WasmInstruction::I32Const(leaf_offset as i32));
                                body.instruction(&WasmInstruction::I32Add);
                            }
                            body.instruction(&WasmInstruction::I32Load(MemArg {
                                offset: 0,
                                align: 2,
                                target: wasm_encoder::MemArgTarget::Memory(0),
                                ordering: None,
                            }));
                            body.instruction(&WasmInstruction::I32Const(
                                string_descriptor::SIZE as i32,
                            ));
                            body.instruction(&WasmInstruction::MemoryCopy {
                                src_mem: 0,
                                dst_mem: 0,
                            });
                            emit_operand(body, function, param_count, value, layout, frame)?;
                            if leaf_offset != 0 {
                                body.instruction(&WasmInstruction::I32Const(leaf_offset as i32));
                                body.instruction(&WasmInstruction::I32Add);
                            }
                            body.instruction(&WasmInstruction::LocalGet(view_parameter));
                            if ordinal != 0 {
                                body.instruction(&WasmInstruction::I32Const(
                                    (ordinal as u32 * string_descriptor::SIZE) as i32,
                                ));
                                body.instruction(&WasmInstruction::I32Add);
                            }
                            emit_store(body, Primitive::U32);
                            for _ in path {
                                body.instruction(&WasmInstruction::End);
                            }
                        }
                    }
                    // The aggregate pointer precedes the optional descriptor
                    // pointer in the Wasm ABI.
                    let result_parameter = param_count
                        - 1
                        - u32::from(function.signature.borrowed_result_source.is_some());
                    body.instruction(&WasmInstruction::LocalGet(result_parameter));
                    emit_operand(body, function, param_count, value, layout, frame)?;
                    body.instruction(&WasmInstruction::I32Const(aggregate_bytes(
                        &layout.structs,
                        &ty,
                    )? as i32));
                    body.instruction(&WasmInstruction::MemoryCopy {
                        src_mem: 0,
                        dst_mem: 0,
                    });
                } else if ty != Type::Primitive(Primitive::Unit) {
                    emit_operand(body, function, param_count, value, layout, frame)?;
                }
            }
            if let Some(frame) = frame {
                frame.restore(body);
            }
            body.instruction(&WasmInstruction::Return);
        }
        TerminatorKind::Unreachable => {
            body.instruction(&WasmInstruction::Unreachable);
        }
    };
    Ok(())
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_edge(
    body: &mut wasm_encoder::Function,
    function: &Function,
    target: BlockId,
    arguments: &[Operand],
    pc: u32,
    param_count: u32,
    layout: &FrameLayout,
    frame: Option<FrameState>,
) -> Result<(), String> {
    let parameters = &function.blocks[target.0 as usize].parameters;
    // Stage every argument on the operand stack before assigning any target
    // parameter. This gives block edges parallel-copy semantics, including
    // swaps and loop backedges.
    // Array parameters live in frame cells: their arguments are copied in
    // memory after the scalars are staged, so they take no stack slot.
    let is_array =
        |parameter: &memobits_ir::ValueId| is_aggregate(&function.values[parameter.0 as usize]);
    for (argument, parameter) in arguments.iter().zip(parameters) {
        if !is_array(parameter) {
            emit_operand(body, function, param_count, argument, layout, frame)?;
        }
    }
    for (argument, parameter) in arguments.iter().zip(parameters) {
        if is_array(parameter) {
            let cell = array_cell_of(layout, Slot::Value(parameter.0))?;
            emit_array_copy(body, function, param_count, cell, argument, layout, frame)?;
        }
    }
    for parameter in parameters.iter().rev() {
        if !is_array(parameter) {
            body.instruction(&WasmInstruction::LocalSet(value_local(
                function,
                param_count,
                *parameter,
            )));
        }
    }
    body.instruction(&WasmInstruction::I32Const(target.0 as i32));
    body.instruction(&WasmInstruction::LocalSet(pc));
    Ok(())
}
