//! Inline one non-trapping operation at a time. Never clone a body or
//! remove a callee, which may also be exported or used as a function value.
use memobits_ir::{
    Access, BinaryOp, Function, InstructionKind as Inst, Primitive, Program, Source,
    TerminatorKind, Type, UseMode,
};

fn operation(f: &Function, automatic: bool) -> Option<BinaryOp> {
    if memobits_ir::is_host_import(f) {
        return None;
    }
    let [block] = f.blocks.as_slice() else {
        return None;
    };
    let [x, y] = f.parameter_locals.as_slice() else {
        return None;
    };
    let ty = &f.signature.parameters.first()?.ty;
    if !(matches!(ty, Type::Primitive(Primitive::I32))
        || automatic
            && matches!(
                ty,
                Type::Primitive(Primitive::U32 | Primitive::I64 | Primitive::U64)
            ))
        || f.signature.parameters.len() != 2
        || f.signature
            .parameters
            .iter()
            .any(|p| p.access != Access::Owned || &p.ty != ty)
    {
        return None;
    }
    let [capture, result] = block.instructions.as_slice() else {
        return None;
    };
    let Inst::Capture(input) = capture.kind else {
        return None;
    };
    let Inst::Binary { op, left, right } = result.kind else {
        return None;
    };
    let TerminatorKind::Return(Some(output)) = block.terminator.kind else {
        return None;
    };
    if input.source != Source::Local(*x)
        || left.source != Source::Value(capture.output?)
        || right.source != Source::Local(*y)
        || output.source != Source::Value(result.output?)
    {
        return None;
    }
    use BinaryOp::*;
    match op {
        Less | LessEqual | Greater | GreaterEqual | Equal | NotEqual
            if *f.signature.result == Type::Primitive(Primitive::Bool) =>
        {
            Some(op)
        }
        Saturating(_)
            if automatic
                && matches!(ty, Type::Primitive(Primitive::I32 | Primitive::U32))
                && f.signature.result.as_ref() == ty =>
        {
            Some(op)
        }
        _ => None,
    }
}

// A return path to this block is a static hint of repeated execution.
// Give up on large cycles to bound compile time independently of CFG depth.
pub(super) fn in_loop(f: &Function, origin: usize) -> bool {
    let mut seen = vec![origin];
    let mut next = 0;
    let mut budget = 64;
    while next < seen.len() {
        let Some(block) = f.blocks.get(seen[next]) else {
            return false;
        };
        next += 1;
        for edge in block.terminator.kind.edges() {
            if budget == 0 {
                return false;
            }
            budget -= 1;
            let id = edge.target.0 as usize;
            if id == origin {
                return true;
            }
            if !seen.contains(&id) {
                seen.push(id);
            }
        }
    }
    false
}

struct Site {
    function: usize,
    block: usize,
    instruction: usize,
    replacement: Inst,
}

fn candidates(program: &Program, limit: usize, automatic: bool) -> Vec<Site> {
    let mut sites = Vec::new();
    for (function, f) in program.functions.iter().enumerate() {
        for (block, b) in f.blocks.iter().enumerate() {
            let mut repeated = false;
            for (instruction, inst) in b.instructions.iter().enumerate() {
                let Inst::Call { callee, arguments } = &inst.kind else {
                    continue;
                };
                let Source::Function(id) = callee.source else {
                    continue;
                };
                let [left, right] = arguments.as_slice() else {
                    continue;
                };
                let Some(op) = program
                    .functions
                    .get(id.0 as usize)
                    .and_then(|f| operation(f, automatic))
                else {
                    continue;
                };
                if !repeated && !in_loop(f, block) {
                    break;
                }
                repeated = true;
                // Argument evaluation and captures already precede the call.
                let mut left = *left;
                let mut right = *right;
                left.mode = UseMode::Read;
                right.mode = UseMode::Read;
                sites.push(Site {
                    function,
                    block,
                    instruction,
                    replacement: Inst::Binary { op, left, right },
                });
                if sites.len() == limit {
                    return sites;
                }
            }
        }
    }
    sites
}

/// Test applicability without cloning or mutating the input.
pub fn has_inline_candidate(program: &Program) -> bool {
    !candidates(program, 1, false).is_empty()
}

/// Replace at most 32 calls with one comparison each. Requires verified IR.
/// No new locals, stack frame, source spans or transitive calls are introduced.
pub fn inline_comparisons(program: &mut Program) {
    inline(program, false)
}

pub(super) fn counts(program: &Program) -> (usize, usize) {
    let sites = candidates(program, 32, true);
    let expanding = sites
        .iter()
        .filter(|s| {
            matches!(
                s.replacement,
                Inst::Binary {
                    op: BinaryOp::Saturating(_),
                    ..
                }
            )
        })
        .count();
    (sites.len(), expanding)
}

#[cfg(test)]
fn automatic_candidate(program: &Program) -> bool {
    counts(program).0 > 0
}

pub(super) fn automatic_inline(program: &mut Program) {
    inline(program, true)
}

fn inline(program: &mut Program, automatic: bool) {
    for site in candidates(program, 32, automatic) {
        program.functions[site.function].blocks[site.block].instructions[site.instruction].kind =
            site.replacement;
    }
}

#[test]
fn automatic_inlining_preserves_the_manual_subset() {
    for (op, accepted) in [
        ("x.saturating_mul(y)", true),
        ("x / y", false),
        ("x + y", false),
    ] {
        let mut program = super::repeated::lower(&format!("fn main() -> u32 {{ var n := 0u32; loop i in 0..4u32 {{ n = calc(n,i); }} n }} fn calc(x:u32,y:u32) -> u32 {{ {op} }}"));
        assert!(!has_inline_candidate(&program));
        assert_eq!(automatic_candidate(&program), accepted);
        automatic_inline(&mut program);
        super::verify(&program).unwrap();
        assert!(!automatic_candidate(&program));
    }
}

#[test]
fn automatic_wide_comparisons_keep_the_manual_pass_narrow() {
    for ty in ["i64", "u64"] {
        let mut p = super::repeated::lower(&format!(
            "fn main() -> i32 {{ var n := 0; loop i in 0..4u32 {{
              if less(i as {ty}, 3{ty}) {{ n = n + 1; }}
            }} n }} fn less(x:{ty},y:{ty}) -> bool {{ x < y }}"
        ));
        assert!(!has_inline_candidate(&p));
        assert!(automatic_candidate(&p));
        automatic_inline(&mut p);
        super::verify(&p).unwrap();
        assert!(!automatic_candidate(&p));
    }
}
