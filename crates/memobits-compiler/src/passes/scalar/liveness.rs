//! Backward marking for primitive-only functions. Keep the original block
//! parameters and every edge argument, including loop backedges.
use super::{BinaryOp, Function, Inst, Operand, Source};
use memobits_ir::{Instruction, LocalKind, UnaryOp, UseMode};

// The general effect summary is conservative for arithmetic. Only admit
// operations whose primitive semantics are total, with read-only inputs.
fn total(inst: &Instruction) -> bool {
    use BinaryOp::*;
    match &inst.kind {
        Inst::Capture(source)
        | Inst::Copy { source }
        | Inst::Unary {
            op: UnaryOp::Not | UnaryOp::Complement | UnaryOp::Plus,
            operand: source,
        } => source.mode == UseMode::Read,
        Inst::Binary {
            op:
                Less | LessEqual | Greater | GreaterEqual | Equal | NotEqual | And | Or | Saturating(_),
            left,
            right,
        } => left.mode == UseMode::Read && right.mode == UseMode::Read,
        _ => super::super::discardable(inst),
    }
}

pub(super) struct Dead {
    values: Vec<bool>,
    locals: Vec<bool>,
}

impl Dead {
    pub(super) fn contains(&self, inst: &Instruction) -> bool {
        match inst.kind {
            Inst::Assign { target, .. } => self.locals[target.0 as usize],
            _ => inst.output.is_some_and(|id| self.values[id.0 as usize]),
        }
    }

    pub(super) fn count(&self) -> usize {
        self.values
            .iter()
            .chain(&self.locals)
            .filter(|&&dead| dead)
            .count()
    }
}

// Manual selection may inspect an unverified revision. Defer malformed
// indices to the ordinary verifier rather than indexing through them.
pub(super) fn analyze(f: &Function) -> Option<Dead> {
    debug_assert!(super::scalar(f));
    let mut values = vec![None; f.values.len()];
    let mut locals = vec![None; f.locals.len()];
    let mut assigned = vec![false; f.locals.len()];
    for id in &f.parameter_locals {
        *assigned.get_mut(id.0 as usize)? = true;
    }
    let instructions = || f.blocks.iter().flat_map(|b| &b.instructions);
    for inst in instructions() {
        if let Some(id) = inst.output {
            *values.get_mut(id.0 as usize)? = total(inst).then_some(inst);
        }
    }
    // An ordinary let consumes its fresh primitive SSA temporary. Never
    // erase a move out of a local, a parameter write, a reassignment, or
    // the consumption of an effectful result or a block parameter.
    for inst in instructions() {
        if let Inst::Assign {
            target,
            value,
            initialize,
        } = inst.kind
        {
            let i = target.0 as usize;
            let local = f.locals.get(i)?;
            let repeated = std::mem::replace(&mut assigned[i], true);
            locals[i] = (!repeated
                && initialize
                && !local.mutable
                && local.kind == LocalKind::Ordinary
                && value.mode == UseMode::Consume
                && matches!(value.source, Source::Value(id) if values.get(id.0 as usize)?.is_some()))
            .then_some(inst);
        }
    }
    // A definition remains in the table until a live use reaches it.
    // Taking each entry at most once bounds the walk even across cycles.
    let mut work = Vec::new();
    let mut mark = |operand: &Operand| work.push(operand.source);
    for inst in instructions() {
        let candidate = match inst.kind {
            Inst::Assign { target, .. } => locals[target.0 as usize].is_some(),
            _ => inst
                .output
                .is_some_and(|id| values[id.0 as usize].is_some()),
        };
        if !candidate {
            inst.kind.for_each_operand(&mut mark);
        }
    }
    for block in &f.blocks {
        block.terminator.kind.for_each_operand(&mut mark);
    }
    while let Some(source) = work.pop() {
        let definition = match source {
            Source::Value(id) => values.get_mut(id.0 as usize)?.take(),
            Source::Local(id) => locals.get_mut(id.0 as usize)?.take(),
            Source::Function(_) => None,
        };
        if let Some(inst) = definition {
            inst.kind
                .for_each_operand(|operand| work.push(operand.source));
        }
    }
    Some(Dead {
        values: values.iter().map(Option::is_some).collect(),
        locals: locals.iter().map(Option::is_some).collect(),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::passes::{self, repeated::lower};
    use memobits_ir::Program;

    fn check(text: &str) -> Program {
        let original = lower(text);
        let selected = passes::select_scalar(&original, false, true);
        assert_eq!(selected.len(), 1);
        let mut manual = original.clone();
        passes::dead_code(&mut manual);
        passes::verify(&manual).unwrap();
        assert!(passes::select_scalar(&manual, false, true).is_empty());
        let auto = passes::optimize(&original).unwrap();
        assert!(auto
            .decisions
            .iter()
            .any(|s| s.starts_with("Prune: applied")));
        assert_eq!(analyze(&auto.program.functions[0]).unwrap().count(), 0);
        manual
    }

    #[test]
    fn untaken_definitions_do_not_earn_profile_credit() {
        let p = lower("fn main()->i32 { if false { let a := 1; let b := a < 2; 3 } else { 42 } }");
        let (sites, ops, _) = super::super::pruning_counts(&p, Some(&[50]));
        assert!(sites > 1);
        assert_eq!(ops, 50); // Only the condition runs.
    }

    #[test]
    fn dead_let_chain_disappears_in_one_pass() {
        let p = check("fn main()->i32 { let a := 1; let b := a; let c := b < 3; let d := !c; 42 }");
        assert_eq!(p.functions[0].values.len(), 1);
        assert_eq!(p.functions[0].blocks[0].instructions.len(), 1);
    }

    #[test]
    fn keep_mutations_shared_inputs_and_dynamic_edges() {
        let p = check(
            "fn main()->i32 {
            var n := 0;
            loop if n < 2 { let dead := n == 0; n += 1; }
            let shared := n < 3;
            let unused := !shared;
            if shared { 42 } else { n }
        }",
        );
        let ops = p.functions[0].blocks.iter().flat_map(|b| &b.instructions);
        assert_eq!(
            ops.filter(|i| matches!(
                i.kind,
                Inst::Binary {
                    op: BinaryOp::Less,
                    ..
                }
            ))
            .count(),
            2
        );
    }

    #[test]
    fn keep_reachable_call_and_trap_with_unused_result() {
        let p = check(
            "fn main()->i32 {
            let n := helper(); let quotient := 42 / n;
            let unused := quotient < 1; 42
        } fn helper()->i32 { 0 }",
        );
        let mut ops = p.functions[0].blocks.iter().flat_map(|b| &b.instructions);
        assert!(ops.any(|i| matches!(i.kind, Inst::Call { .. })));
        assert!(ops.any(|i| matches!(
            i.kind,
            Inst::Binary {
                op: BinaryOp::Divide,
                ..
            }
        )));
    }
}
