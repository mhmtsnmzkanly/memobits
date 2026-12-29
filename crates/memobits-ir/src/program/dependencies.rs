//! Compare edges only when a global input changed. The baseline is valid,
//! but a candidate can have missing functions or malformed closure targets.
use super::{CheckedGlobals, Function, Program};
use crate::heap_strings::patterns::call_targets;
use crate::{Constant, FunctionId, InstructionKind, Operand, Source};

fn same_declaration(a: &Function, b: &Function) -> bool {
    a.path == b.path && a.signature == b.signature && a.parameter_locals == b.parameter_locals
}

pub(super) fn compare(
    previous: (&Program, &CheckedGlobals),
    current: (&Program, &CheckedGlobals),
    moved: &[bool],
    reused: &mut Vec<bool>,
    unchanged_inputs: &mut Vec<bool>,
) {
    let (old, before) = previous;
    let (new, after) = current;
    let same_body = |i: usize, a: &Function, b: &Function| moved.get(i) == Some(&true) || a == b;
    let types = crate::type_dependencies::Changes::new(old, new);
    let pairs = old.functions.iter().zip(&new.functions);
    if types.is_empty()
        && old.functions.len() == new.functions.len()
        && before.strings == after.strings
        && before.targets == after.targets
        && pairs.clone().all(|(a, b)| same_declaration(a, b))
    {
        reused.extend(pairs.enumerate().map(|(i, (a, b))| same_body(i, a, b)));
        return;
    }

    // Index by stable function slot. A removed target has no entry, while
    // newly added slots cannot have been referenced directly by a valid IR.
    let declarations: Vec<_> = pairs
        .clone()
        .map(|(a, b)| same_declaration(a, b) && types.unchanged_signature(&b.signature))
        .collect();
    let stable = |index: usize| {
        declarations.get(index) == Some(&true)
            && before.strings.get(index) == after.strings.get(index)
    };

    for (index, (a, b)) in pairs.enumerate() {
        if !same_body(index, a, b) || !types.unchanged(b) {
            reused.push(false);
            continue;
        }
        let mut inputs = true;
        let mut structural = stable(index);
        let mut direct = |target: FunctionId| {
            let slot = target.0 as usize;
            inputs &= declarations.get(slot) == Some(&true);
            structural &= stable(slot);
        };
        let mut indirect = true;
        for block in &b.blocks {
            for instruction in &block.instructions {
                match &instruction.kind {
                    InstructionKind::ClosureNew { function, .. }
                    | InstructionKind::ClosureOwned { function, .. }
                    | InstructionKind::Constant(Constant::Function(function)) => direct(*function),
                    InstructionKind::Call { callee, .. }
                        if indirect && !matches!(callee.source, Source::Function(_)) =>
                    {
                        let targets = call_targets(old, a, callee, &before.targets);
                        indirect = targets == call_targets(new, b, callee, &after.targets)
                            && targets.into_iter().all(stable);
                    }
                    _ => {}
                }
                instruction
                    .kind
                    .for_each_operand(|operand| visit(operand, &mut direct));
            }
            block
                .terminator
                .kind
                .for_each_operand(|operand| visit(operand, &mut direct));
        }
        reused.push(structural && indirect);
        if inputs && !(structural && indirect) {
            unchanged_inputs.resize(index + 1, false);
            unchanged_inputs[index] = true;
        }
    }
}

fn visit(operand: &Operand, direct: &mut impl FnMut(FunctionId)) {
    if let Source::Function(target) = operand.source {
        direct(target);
    }
}
