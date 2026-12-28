//! Block-local reuse of total integer operations on stable parameters.
use memobits_ir::{
    Access, BinaryOp, Function, Instruction, InstructionKind as Inst, LocalId, Operand, Program,
    Source, Type, UseMode, ValueId,
};
use std::collections::{HashMap, HashSet};

pub(super) fn parameters(f: &Function) -> HashSet<LocalId> {
    let mut stable: HashSet<_> = f
        .parameter_locals
        .iter()
        .copied()
        .zip(&f.signature.parameters)
        .filter_map(|(id, param)| {
            let local = f.locals.get(id.0 as usize)?;
            let Type::Primitive(ty) = local.ty else {
                return None;
            };
            (!local.mutable
                && param.access == Access::Owned
                && ty.integer_kind().is_some_and(|kind| kind.bits <= 32))
            .then_some(id)
        })
        .collect();
    // Raw checked IR can contain an initializing assignment to an incoming
    // local. Do not infer stability solely from its source mutability flag.
    if !stable.is_empty() {
        for instruction in f.blocks.iter().flat_map(|b| &b.instructions) {
            if let Inst::Assign { target, .. } = instruction.kind {
                stable.remove(&target);
            }
            instruction.kind.for_each_operand(|op| {
                if let (Source::Local(id), UseMode::Share | UseMode::Consume) = (op.source, op.mode)
                {
                    stable.remove(&id);
                }
            });
        }
    }
    stable
}

// Lowering captures the left parameter before evaluating the right one.
// Both reads must refer to the original incoming integers. In particular,
// immutable lexical bindings can be initialized again on each iteration.
pub(super) fn expression(
    pair: &[Instruction],
    stable: &HashSet<LocalId>,
) -> Option<(BinaryOp, LocalId, LocalId)> {
    let [capture, result] = pair else { return None };
    let Inst::Capture(input) = capture.kind else {
        return None;
    };
    let Inst::Binary { op, left, right } = result.kind else {
        return None;
    };
    let (Source::Local(x), Source::Local(y)) = (input.source, right.source) else {
        return None;
    };
    use BinaryOp::*;
    if !matches!(
        op,
        Less | LessEqual | Greater | GreaterEqual | Equal | NotEqual | Saturating(_)
    ) || left.source != Source::Value(capture.output?)
        || [input, left, right]
            .iter()
            .any(|operand| operand.mode != UseMode::Read)
        || !stable.contains(&x)
        || !stable.contains(&y)
    {
        return None;
    }
    // Normalize only the lookup key. Preserve capture order and every
    // original operand (including spans) for the first evaluation.
    if x.0 > y.0 {
        use memobits_core::Math;
        let reversed = match op {
            Less => Greater,
            Greater => Less,
            LessEqual => GreaterEqual,
            GreaterEqual => LessEqual,
            Equal | NotEqual | Saturating(Math::Add | Math::Mul) => op,
            // Saturating subtraction is directional even for unsigned types.
            _ => return Some((op, x, y)),
        };
        return Some((reversed, y, x));
    }
    Some((op, x, y))
}

fn replacements(f: &Function, limit: usize) -> Vec<(usize, usize, ValueId)> {
    let stable = parameters(f);
    let mut sites = Vec::new();
    if stable.is_empty() {
        return sites;
    }
    for (b, block) in f.blocks.iter().enumerate() {
        let mut available = HashMap::new();
        for (i, pair) in block.instructions.windows(2).enumerate() {
            let Some(key) = expression(pair, &stable) else {
                continue;
            };
            let Some(output) = pair[1].output else {
                continue;
            };
            let first = *available.entry(key).or_insert(output);
            if first != output {
                sites.push((b, i + 1, first));
                if sites.len() == limit {
                    return sites;
                }
            }
        }
    }
    sites
}

pub(super) fn count(program: &[memobits_ir::Function]) -> usize {
    program
        .iter()
        .map(|f| replacements(f, usize::MAX).len())
        .sum()
}

#[cfg(test)]
fn applicable(program: &Program) -> bool {
    count(&program.functions) > 0
}

pub(super) fn apply(program: &mut Program) {
    program.functions.iter_mut().for_each(reuse);
}

pub(super) fn reuse(f: &mut memobits_ir::Function) {
    for (b, i, first) in replacements(f, usize::MAX) {
        let inst = &mut f.blocks[b].instructions[i];
        inst.kind = Inst::Capture(Operand {
            source: Source::Value(first),
            mode: UseMode::Read,
            span: inst.span,
        });
    }
}

#[cfg(test)]
pub(super) fn lower(source: &str) -> Program {
    let parsed = memobits_syntax::parse(memobits_diagnostics::SourceId(1), source);
    memobits_analysis::lower_module(&parsed.module, "fixture", &["main".into()]).unwrap()
}

#[test]
fn reuse_only_identical_total_operations() {
    let mut p = lower("fn same(x: i32, y: i32) -> bool { (x < y) == (x < y) }");
    assert!(applicable(&p));
    apply(&mut p);
    super::verify(&p).unwrap();
    assert!(!applicable(&p));
    assert_eq!(
        p.functions[0]
            .blocks
            .iter()
            .flat_map(|b| &b.instructions)
            .filter(|i| matches!(
                i.kind,
                Inst::Binary {
                    op: BinaryOp::Less,
                    ..
                }
            ))
            .count(),
        1
    );
    for source in [
        "fn reversed(x: i32, y: i32) -> bool { (x < y) == (y < x) }",
        "fn checked(x: i32, y: i32) -> bool { (x / y) == (x / y) }",
        "fn changed(var x: i32, y: i32) -> bool { let a := x < y; x += 1; a == (x < y) }",
        "fn split(x: i32, y: i32) -> bool { if x < y { x < y } else { false } }",
    ] {
        assert!(!applicable(&lower(source)), "{source}");
    }
}

#[test]
fn saturation_matches_only_narrow_owned_integers() {
    for ty in ["u8", "i8", "u16", "i16", "u32", "i32", "u64", "i64"] {
        let mut p = lower(&format!(
            "fn products(x: {ty}, y: {ty}) -> bool {{ x.saturating_mul(y) == x.saturating_mul(y) }}"
        ));
        assert_eq!(applicable(&p), !ty.ends_with("64"), "{ty}");
        apply(&mut p);
        super::verify(&p).unwrap();
        assert!(!applicable(&p));
    }
}

#[test]
fn incoming_binding_with_an_initialization_is_not_stable() {
    let mut p = lower("fn same(x: i32, y: i32) -> bool { (x < y) == (x < y) }");
    let f = &mut p.functions[0];
    let x = f.parameter_locals[0];
    let y = f.parameter_locals[1];
    f.blocks[0].instructions.insert(
        2,
        Instruction {
            output: None,
            span: Some(f.span),
            kind: Inst::Assign {
                target: x,
                initialize: true,
                value: Operand {
                    source: Source::Local(y),
                    mode: UseMode::Read,
                    span: Some(f.span),
                },
            },
        },
    );
    super::verify(&p).unwrap();
    assert!(!applicable(&p));
}

#[test]
fn reversed_parameters_share_only_equivalent_operations() {
    for (first, second) in [
        ("x < y", "y > x"),
        ("y < x", "x > y"),
        ("x <= y", "y >= x"),
        ("x >= y", "y <= x"),
        ("y == x", "x == y"),
        ("x != y", "y != x"),
        ("y.saturating_add(x)", "x.saturating_add(y)"),
        ("x.saturating_mul(y)", "y.saturating_mul(x)"),
        ("y.saturating_sub(x)", "y.saturating_sub(x)"),
    ] {
        for ty in ["u8", "i16", "u32", "i32"] {
            let source = format!("fn pair(x:{ty}, y:{ty})->bool {{ ({first}) == ({second}) }}");
            let mut p = lower(&source);
            assert_eq!(count(&p.functions), 1, "{source}");
            apply(&mut p);
            super::verify(&p).unwrap();
            assert!(!applicable(&p), "{source}");
        }
    }
    for source in [
        "fn sub(x:u8,y:u8)->bool { x.saturating_sub(y) == y.saturating_sub(x) }",
        "fn sub(x:i32,y:i32)->bool { y.saturating_sub(x) == x.saturating_sub(y) }",
        "fn strict(x:i32,y:i32)->bool { (x <= y) == (y > x) }",
        "fn wide(x:u64,y:u64)->bool { x.saturating_add(y) == y.saturating_add(x) }",
        "fn checked(x:i32,y:i32)->bool { x + y == y + x }",
        "fn mixed(x:u32,y:u32)->bool { x.saturating_mul(y) == y.saturating_add(x) }",
        "fn floating(x:f32,y:f32)->bool { (x < y) == (y > x) }",
    ] {
        assert!(!applicable(&lower(source)), "{source}");
    }
}
