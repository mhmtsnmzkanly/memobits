//! Block terminators and control-flow edges.
use super::*;
use memobits_ir::Edge;

/// Every destination must be an enclosing empty label. A table cannot
/// perform argument assignments on individual outgoing edges.
pub(super) fn dense_forward(current: u32, targets: &[(u32, Edge)], default: Option<&Edge>) -> bool {
    let direct = |edge: &Edge| edge.target.0 > current && edge.arguments.is_empty();
    // Short compare chains are cheaper on the measured interpreter.
    targets.len() >= 5
        && targets
            .iter()
            .enumerate()
            .all(|(i, (tag, edge))| *tag as usize == i && direct(edge))
        && default.is_none_or(direct)
}

pub(crate) fn compile_terminator(
    body: &mut wasm_encoder::Function,
    terminator: &TerminatorKind,
    function: &Function,
    pc: u32,
    table_block: Option<u32>,
    optimize_dispatch: bool,
    param_count: u32,
    frame: Option<FrameState>,
    layout: &FrameLayout,
    types: &[TypeDef],
) -> Result<(), String> {
    let jump = |body: &mut wasm_encoder::Function,
                target: BlockId,
                arguments: &[Operand],
                nested: u32|
     -> Result<(), String> {
        emit_edge_arguments(
            body,
            function,
            target,
            arguments,
            param_count,
            layout,
            frame,
        )?;
        // Forward table edges exit directly to the target. Backedges cross
        // the remaining labels plus the invalid-PC guard to reach the loop.
        // A conditional arm contributes one additional label in either mode.
        let depth = match table_block {
            Some(i) if target.0 > i => target.0 - i - 1,
            current => {
                body.instruction(&WasmInstruction::I32Const(target.0 as i32));
                body.instruction(&WasmInstruction::LocalSet(pc));
                current.map_or(1, |i| function.blocks.len() as u32 - i)
            }
        };
        // Ending the innermost block enters its immediate successor.
        // A nested conditional or dispatcher loop still needs the branch.
        if !(optimize_dispatch && table_block.is_some() && nested == 0 && depth == 0) {
            body.instruction(&WasmInstruction::Br(depth + nested));
        }
        Ok(())
    };
    match terminator {
        TerminatorKind::Goto(edge) => {
            jump(body, edge.target, &edge.arguments, 0)?;
        }
        TerminatorKind::Branch {
            condition,
            then_edge,
            else_edge,
        } => {
            emit_operand(body, function, param_count, condition, layout, frame)?;
            body.instruction(&WasmInstruction::If(BlockType::Empty));
            jump(body, then_edge.target, &then_edge.arguments, 1)?;
            body.instruction(&WasmInstruction::Else);
            jump(body, else_edge.target, &else_edge.arguments, 1)?;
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
            if let Some(current) = table_block
                .filter(|&i| optimize_dispatch && dense_forward(i, targets, default.as_ref()))
            {
                let depth = |edge: &Edge| edge.target.0 - current - 1;
                emit_operand(body, function, param_count, tag, layout, frame)?;
                body.instruction(&WasmInstruction::BrTable(
                    std::borrow::Cow::Owned(tested.iter().map(|(_, edge)| depth(edge)).collect()),
                    depth(fallthrough),
                ));
                return Ok(());
            }
            for (variant, edge) in tested {
                emit_operand(body, function, param_count, tag, layout, frame)?;
                body.instruction(&WasmInstruction::I32Const(*variant as i32));
                body.instruction(&WasmInstruction::I32Eq);
                body.instruction(&WasmInstruction::If(BlockType::Empty));
                jump(body, edge.target, &edge.arguments, 1)?;
                body.instruction(&WasmInstruction::End);
            }
            jump(body, fallthrough.target, &fallthrough.arguments, 0)?;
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
fn emit_edge_arguments(
    body: &mut wasm_encoder::Function,
    function: &Function,
    target: BlockId,
    arguments: &[Operand],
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
    Ok(())
}

#[test]
fn dense_dispatch_rejects_gaps_backedges_and_edge_assignments() {
    let edge = |target| Edge {
        target: BlockId(target),
        arguments: Vec::new(),
    };
    let mut targets = [
        (0, edge(3)),
        (1, edge(4)),
        (2, edge(5)),
        (3, edge(6)),
        (4, edge(7)),
    ];
    assert!(!dense_forward(2, &targets[..4], None));
    assert!(dense_forward(2, &targets, Some(&edge(5))));
    assert!(dense_forward(2, &targets, None));
    assert!(!dense_forward(2, &targets, Some(&edge(1))));
    assert!(!dense_forward(3, &targets, None));
    targets[1].0 = 2;
    assert!(!dense_forward(2, &targets, Some(&edge(5))));
    targets[1].0 = 1;
    targets[1].1.arguments.push(Operand {
        source: Source::Local(LocalId(0)),
        mode: memobits_ir::UseMode::Read,
        span: None,
    });
    assert!(!dense_forward(2, &targets, None));
}
