use memobits_ir::{
    Access, Block, Edge, Function, Instruction, InstructionKind, LocalId, Operand, Program, Source,
    Type, TypeDefKind, ValueId,
};
use std::collections::{BTreeSet, VecDeque};

#[derive(Clone, Default)]
pub(super) struct Liveness {
    outs: Vec<Vec<bool>>,
}

pub(super) fn reachable(function: &Function) -> Vec<bool> {
    let mut seen = vec![false; function.blocks.len()];
    let mut queue = VecDeque::from([function.entry]);
    while let Some(block) = queue.pop_front() {
        let index = block.0 as usize;
        if index >= seen.len() || seen[index] {
            continue;
        }
        seen[index] = true;
        for edge in function.blocks[index].terminator.kind.edges() {
            queue.push_back(edge.target);
        }
    }
    seen
}

pub(super) fn slot_count(function: &Function) -> usize {
    function.locals.len() + function.values.len()
}

pub(super) fn slot(source: Source, function: &Function) -> Option<usize> {
    match source {
        Source::Local(LocalId(index)) => Some(index as usize),
        Source::Value(ValueId(index)) => Some(function.locals.len() + index as usize),
        Source::Function(_) => None,
    }
}

pub(super) fn type_at(function: &Function, source: Source) -> Option<&Type> {
    match source {
        Source::Local(local) => function.locals.get(local.0 as usize).map(|local| &local.ty),
        Source::Value(value) => function.values.get(value.0 as usize),
        Source::Function(_) => None,
    }
}

pub(super) fn is_reference(ty: &Type) -> bool {
    matches!(ty, Type::Reference { .. })
}

pub(super) fn is_borrow_option(program: &Program, ty: &Type) -> bool {
    borrow_option_count(program, ty) != 0
}

/// Count view-bearing fields, saturating at two. Indexing is tracked by
/// the projection path, so an array here counts as one field.
pub(super) fn borrow_option_count(program: &Program, ty: &Type) -> usize {
    fn count(program: &Program, ty: &Type, active: &mut BTreeSet<u32>) -> usize {
        match ty {
            Type::Struct(id) => {
                if !active.insert(id.0) {
                    return 0;
                }
                let result = program
                    .types
                    .get(id.0 as usize)
                    .and_then(|definition| match &definition.kind {
                        TypeDefKind::Struct { fields } => Some(
                            fields
                                .iter()
                                .map(|field| count(program, &field.ty, active))
                                .fold(0, |n, fields| (n + fields).min(2)),
                        ),
                        _ => None,
                    })
                    .unwrap_or(0);
                active.remove(&id.0);
                result
            }
            Type::Enum(id) => {
                if !active.insert(id.0) {
                    return 0;
                }
                let result = program
                    .types
                    .get(id.0 as usize)
                    .and_then(|definition| match &definition.kind {
                        TypeDefKind::Enum { variants }
                            if definition.path.name.ends_with(")?")
                                && matches!(variants.as_slice(), [some, none]
                                    if some.name == "Some" && none.name == "None" && none.payload.is_empty()) =>
                        {
                            Some(variants[0].payload.first().map_or(0, |payload| match payload {
                                Type::Reference {
                                    access: Access::Borrow,
                                    inner,
                                } if **inner == Type::String => 1,
                                other => count(program, other, active),
                            }))
                        }
                        _ => None,
                    })
                    .unwrap_or(0);
                active.remove(&id.0);
                result
            }
            Type::Array { element, .. } => count(program, element, active),
            _ => 0,
        }
    }

    count(program, ty, &mut BTreeSet::new())
}

/// A function value may be a closure that holds loans on its captures. Its
/// provenance travels with it like a reference's, but it stays a scalar
/// (copied by reading), so the reference transport rules do not apply.
pub(super) fn is_function(ty: &Type) -> bool {
    matches!(ty, Type::Function(_))
}

fn mark_operand(live: &mut [bool], function: &Function, operand: &Operand) {
    mark_source(live, function, operand.source);
}

fn mark_source(live: &mut [bool], function: &Function, source: Source) {
    if let Some(index) = slot(source, function) {
        if let Some(mark) = live.get_mut(index) {
            *mark = true;
        }
    }
}

fn mark_instruction_uses(live: &mut [bool], function: &Function, kind: &InstructionKind) {
    kind.for_each_operand(|operand| mark_operand(live, function, operand));
    // List mutations address the receiver directly by local slot.
    if let InstructionKind::ListPush { target, .. }
    | InstructionKind::ListPop { target }
    | InstructionKind::ListClear { target }
    | InstructionKind::ListReserve { target, .. }
    | InstructionKind::ListTryReserve { target, .. }
    | InstructionKind::ListShrink { target }
    | InstructionKind::ListRemove { target, .. }
    | InstructionKind::ListInsert { target, .. } = kind
    {
        mark_source(live, function, Source::Local(*target));
    }
}

fn kill_instruction_def(function: &Function, instruction: &Instruction, live: &mut [bool]) {
    if let Some(output) = instruction.output {
        if let Some(slot) = live.get_mut(function.locals.len() + output.0 as usize) {
            *slot = false;
        }
    }
    if let InstructionKind::Assign { target, .. } = instruction.kind {
        if let Some(slot) = live.get_mut(target.0 as usize) {
            *slot = false;
        }
    }
}

fn map_edge_liveness(function: &Function, edge: &Edge, entry_live: &[Vec<bool>]) -> Vec<bool> {
    let mut live = entry_live
        .get(edge.target.0 as usize)
        .cloned()
        .unwrap_or_else(|| vec![false; slot_count(function)]);
    if let Some(target) = function.blocks.get(edge.target.0 as usize) {
        for (argument, parameter) in edge.arguments.iter().zip(&target.parameters) {
            let parameter_slot = function.locals.len() + parameter.0 as usize;
            let needed = live.get(parameter_slot).copied().unwrap_or(false);
            if let Some(slot) = live.get_mut(parameter_slot) {
                *slot = false;
            }
            if needed {
                mark_operand(&mut live, function, argument);
            }
        }
    }
    live
}

fn compute_block_entry(function: &Function, block: &Block, mut live: Vec<bool>) -> Vec<bool> {
    block
        .terminator
        .kind
        .for_each_operand(|operand| mark_operand(&mut live, function, operand));
    for instruction in block.instructions.iter().rev() {
        kill_instruction_def(function, instruction, &mut live);
        mark_instruction_uses(&mut live, function, &instruction.kind);
    }
    live
}

pub(super) fn liveness(function: &Function, reachable: &[bool]) -> Liveness {
    let slots = slot_count(function);
    let mut entries = vec![vec![false; slots]; function.blocks.len()];
    let mut outs = vec![vec![false; slots]; function.blocks.len()];
    loop {
        let mut changed = false;
        for (index, block) in function.blocks.iter().enumerate().rev() {
            if !reachable[index] {
                continue;
            }
            let mut out = vec![false; slots];
            for edge in block.terminator.kind.edges() {
                let incoming = map_edge_liveness(function, edge, &entries);
                union_bits(&mut out, &incoming);
            }
            let entry = compute_block_entry(function, block, out.clone());
            if entry != entries[index] || out != outs[index] {
                entries[index] = entry;
                outs[index] = out;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    Liveness { outs }
}

/// Materialize only the current block. Boundary i is before instruction i
/// and after instruction i - 1. The final boundary includes terminator uses.
pub(super) fn block_liveness(
    function: &Function,
    liveness: &Liveness,
    index: usize,
) -> Vec<Vec<bool>> {
    let block = &function.blocks[index];
    // The fixed-point out set is the union of the mapped successor entries.
    let mut live = liveness.outs[index].clone();
    block
        .terminator
        .kind
        .for_each_operand(|operand| mark_operand(&mut live, function, operand));
    let mut boundaries = vec![Vec::new(); block.instructions.len() + 1];
    boundaries[block.instructions.len()] = live.clone();
    for instruction_index in (0..block.instructions.len()).rev() {
        let instruction = &block.instructions[instruction_index];
        kill_instruction_def(function, instruction, &mut live);
        mark_instruction_uses(&mut live, function, &instruction.kind);
        boundaries[instruction_index] = live.clone();
    }
    boundaries
}

pub(super) fn union_bits(target: &mut [bool], source: &[bool]) -> bool {
    let mut changed = false;
    for (target, source) in target.iter_mut().zip(source) {
        if *source && !*target {
            *target = true;
            changed = true;
        }
    }
    changed
}
