use memobits_ir::{
    BinaryOp, BlockId, Constant, Function, InstructionKind as Inst, Operand, Primitive, Program,
    Source, TerminatorKind as Term, Type, ValueId,
};

#[derive(Clone, Copy)]
enum Literal {
    Int(i32),
    Bool(bool),
}

fn literal(values: &[Option<Literal>], operand: Operand) -> Option<Literal> {
    match operand.source {
        Source::Value(id) => values.get(id.0 as usize).copied().flatten(),
        _ => None,
    }
}

fn fold(op: BinaryOp, left: Literal, right: Literal) -> Option<Constant> {
    use BinaryOp::*;
    let (Literal::Int(a), Literal::Int(b)) = (left, right) else {
        return None;
    };
    let n = match op {
        Add => a.checked_add(b)?,
        Subtract => a.checked_sub(b)?,
        Multiply => a.checked_mul(b)?,
        Divide => a.checked_div(b)?,
        Remainder => a.checked_rem(b)?,
        Equal => return Some(Constant::Bool(a == b)),
        NotEqual => return Some(Constant::Bool(a != b)),
        Less => return Some(Constant::Bool(a < b)),
        Greater => return Some(Constant::Bool(a > b)),
        LessEqual => return Some(Constant::Bool(a <= b)),
        GreaterEqual => return Some(Constant::Bool(a >= b)),
        _ => return None,
    };
    Some(Constant::Integer(n.to_string()))
}

struct Facts {
    known: Vec<Option<Literal>>,
    replacements: Vec<(usize, usize, Constant)>,
}

fn scan(function: &Function, rewrite: bool) -> Facts {
    let mut known = vec![None; function.values.len()];
    let mut replacements = Vec::new();
    for (b, block) in function.blocks.iter().enumerate() {
        for (i, inst) in block.instructions.iter().enumerate() {
            let Some(id) = inst.output else { continue };
            let index = id.0 as usize;
            let Some(ty) = function.values.get(index) else {
                continue;
            };
            let value = match &inst.kind {
                Inst::Constant(value) => value,
                Inst::Binary { op, left, right } if rewrite => {
                    let (Some(a), Some(c)) = (literal(&known, *left), literal(&known, *right))
                    else {
                        continue;
                    };
                    let Some(result) = fold(*op, a, c) else {
                        continue;
                    };
                    replacements.push((b, i, result));
                    &replacements.last().unwrap().2
                }
                _ => continue,
            };
            known[index] = match (ty, value) {
                (Type::Primitive(Primitive::I32), Constant::Integer(n)) => {
                    n.parse().ok().map(Literal::Int)
                }
                (Type::Primitive(Primitive::Bool), Constant::Bool(b)) => Some(Literal::Bool(*b)),
                _ => None,
            };
        }
    }
    Facts {
        known,
        replacements,
    }
}

fn scalar(f: &Function) -> bool {
    f.values
        .iter()
        .chain(f.locals.iter().map(|l| &l.ty))
        .all(|ty| matches!(ty, Type::Primitive(_)))
}

fn pruning_candidate(f: &Function, facts: &Facts) -> bool {
    if !scalar(f) {
        return false;
    }
    if !facts.replacements.is_empty() {
        return true;
    }
    let mut unused = vec![false; f.values.len()];
    for block in &f.blocks {
        if let Term::Branch { condition, .. } = block.terminator.kind {
            if matches!(literal(&facts.known, condition), Some(Literal::Bool(_))) {
                return true;
            }
        }
        for inst in &block.instructions {
            if let Some(id) = inst.output {
                if let Some(slot) = unused.get_mut(id.0 as usize) {
                    *slot = super::discardable(inst);
                }
            }
        }
    }
    let mut mark = |o: &Operand| {
        if let Source::Value(id) = o.source {
            if let Some(slot) = unused.get_mut(id.0 as usize) {
                *slot = false;
            }
        }
    };
    for block in &f.blocks {
        for inst in &block.instructions {
            inst.kind.for_each_operand(&mut mark);
        }
        block.terminator.kind.for_each_operand(&mut mark);
    }
    unused.contains(&true)
}

/// Read-only selection avoids cloning and revalidating unchanged programs.
/// The backend still validates the original input when no pass applies.
pub fn select_scalar(program: &Program, folding: bool, pruning: bool) -> Vec<super::Pass> {
    let mut passes: Vec<super::Pass> = Vec::new();
    if !folding && !pruning {
        return passes;
    }
    let mut fold_needed = false;
    let mut prune_needed = false;
    for f in &program.functions {
        let facts = scan(f, folding);
        fold_needed |= !facts.replacements.is_empty();
        prune_needed |= pruning && pruning_candidate(f, &facts);
        if fold_needed == folding && prune_needed == pruning {
            break;
        }
    }
    if fold_needed {
        passes.push(constants);
    }
    if prune_needed {
        passes.push(dead_code);
    }
    passes
}

/// Fold only proven, non-trapping i32 operations on SSA literals.
/// Requires verified IR. Select this pass through [super::emit].
pub fn constants(program: &mut Program) {
    for function in &mut program.functions {
        for (block, i, value) in scan(function, true).replacements {
            function.blocks[block].instructions[i].kind = Inst::Constant(value);
        }
    }
}

/// Prune constant branches in scalar functions, then compact definitions.
/// Requires verified IR. Select this pass through [super::emit].
pub fn dead_code(program: &mut Program) {
    for f in &mut program.functions {
        if !scalar(f) {
            continue;
        }
        let known = scan(f, false).known;
        for block in &mut f.blocks {
            let term = &mut block.terminator.kind;
            if let Term::Branch {
                condition,
                then_edge,
                else_edge,
            } = term
            {
                if let Some(Literal::Bool(taken)) = literal(&known, *condition) {
                    *term = Term::Goto(if taken { then_edge } else { else_edge }.clone());
                }
            }
        }
        prune(f);
    }
}

fn prune(f: &mut Function) {
    let mut live = vec![false; f.blocks.len()];
    let mut work = vec![f.entry];
    while let Some(id) = work.pop() {
        let i = id.0 as usize;
        if !std::mem::replace(&mut live[i], true) {
            work.extend(
                f.blocks[i]
                    .terminator
                    .kind
                    .edges()
                    .into_iter()
                    .map(|e| e.target),
            );
        }
    }
    let mut blocks = vec![BlockId(0); live.len()];
    let mut used = vec![false; f.values.len()];
    let mut mark = |o: &Operand| {
        if let Source::Value(id) = o.source {
            used[id.0 as usize] = true
        }
    };
    let mut next = 0;
    f.blocks = std::mem::take(&mut f.blocks)
        .into_iter()
        .enumerate()
        .filter_map(|(i, b)| {
            if !live[i] {
                return None;
            }
            blocks[i] = BlockId(next);
            next += 1;
            for inst in &b.instructions {
                inst.kind.for_each_operand(&mut mark);
            }
            b.terminator.kind.for_each_operand(&mut mark);
            Some(b)
        })
        .collect();
    f.entry = blocks[f.entry.0 as usize];
    let mut ids = vec![None; used.len()];
    let old = std::mem::take(&mut f.values);
    let mut define = |id: &mut ValueId| {
        let i = id.0 as usize;
        *id = ValueId(f.values.len() as u32);
        ids[i] = Some(*id);
        f.values.push(old[i].clone());
    };
    for block in &mut f.blocks {
        block.parameters.iter_mut().for_each(&mut define);
        block.instructions.retain_mut(|inst| {
            let discardable = super::discardable(inst);
            if let Some(id) = &mut inst.output {
                if !used[id.0 as usize] && discardable {
                    return false;
                }
                define(id);
            }
            true
        });
    }
    let rename = |o: &mut Operand| {
        if let Source::Value(id) = &mut o.source {
            *id = ids[id.0 as usize].expect("reachable use has a dominating definition");
        }
    };
    for block in &mut f.blocks {
        for inst in &mut block.instructions {
            inst.kind.for_each_operand_mut(rename);
        }
        block.terminator.kind.for_each_operand_mut(rename);
        for edge in block.terminator.kind.edges_mut() {
            edge.target = blocks[edge.target.0 as usize];
        }
    }
}

#[test]
fn failed_checked_arithmetic_stays_in_the_guest() {
    use BinaryOp::*;
    use Literal::Int;
    for (op, a, b) in [
        (Add, i32::MAX, 1),
        (Subtract, i32::MIN, 1),
        (Multiply, i32::MAX, 2),
        (Divide, i32::MIN, -1),
        (Divide, 1, 0),
        (Remainder, 1, 0),
    ] {
        assert!(fold(op, Int(a), Int(b)).is_none());
    }
}

// The final SSA id needs no renumbering. Only forward a local read into
// the immediately following return, never across a call or cleanup.
fn return_copy(f: &Function) -> Option<(usize, Operand)> {
    if !scalar(f) || memobits_ir::is_host_import(f) {
        return None;
    }
    let id = ValueId(u32::try_from(f.values.len().checked_sub(1)?).ok()?);
    let (block, source) = f.blocks.iter().enumerate().find_map(|(b, block)| {
        let Term::Return(Some(result)) = block.terminator.kind else {
            return None;
        };
        let last = block.instructions.last()?;
        let Inst::Copy { source } = last.kind else {
            return None;
        };
        (last.output == Some(id)
            && result.source == Source::Value(id)
            && matches!(source.source, Source::Local(_)))
        .then_some((b, source))
    })?;
    // Unreachable blocks can still reference this value in raw IR.
    let mut uses = 0usize;
    let mut count = |o: &Operand| uses += usize::from(o.source == Source::Value(id));
    for b in &f.blocks {
        for inst in &b.instructions {
            inst.kind.for_each_operand(&mut count);
        }
        b.terminator.kind.for_each_operand(&mut count);
    }
    (uses == 1).then_some((block, source))
}

/// Check for a redundant final scalar return copy.
pub fn has_return_copy(program: &Program) -> bool {
    program.functions.iter().any(|f| return_copy(f).is_some())
}

/// Forward a single-use scalar read into the return on verified input.
pub fn return_copies(program: &mut Program) {
    for f in &mut program.functions {
        if let Some((b, source)) = return_copy(f) {
            f.blocks[b].instructions.pop();
            f.values.pop();
            f.blocks[b].terminator.kind = Term::Return(Some(source));
        }
    }
}
