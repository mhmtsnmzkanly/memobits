//! Hoist total parameter-only computations out of cyclic blocks.
use super::{
    inline::in_loop,
    repeated::{expression, parameters},
};
use memobits_ir::{Function, Program};

fn sites(f: &Function, limit: usize) -> Vec<(usize, usize)> {
    let mut sites = Vec::new();
    let stable = parameters(f);
    if stable.is_empty()
        || f.blocks.len() < 2
        || f.blocks.iter().any(|b| {
            b.terminator
                .kind
                .edges()
                .into_iter()
                .any(|e| e.target == f.entry)
        })
    {
        return sites;
    }
    for (b, block) in f.blocks.iter().enumerate() {
        if b == f.entry.0 as usize {
            continue;
        }
        let mut cyclic = false;
        for (i, pair) in block.instructions.windows(2).enumerate() {
            if expression(pair, &stable).is_none() {
                continue;
            }
            if !cyclic && !in_loop(f, b) {
                break;
            }
            cyclic = true;
            sites.push((b, i));
            if sites.len() == limit {
                return sites;
            }
        }
    }
    sites
}

pub(super) fn count(program: &[memobits_ir::Function]) -> usize {
    program.iter().map(|f| sites(f, 32).len()).sum()
}

#[cfg(test)]
fn applicable(program: &Program) -> bool {
    count(&program.functions) > 0
}

pub(super) fn apply(program: &mut Program) {
    program.functions.iter_mut().for_each(hoist);
}

pub(super) fn hoist(f: &mut memobits_ir::Function) {
    // Pairs never overlap. Drain backwards so the stored indices stay valid.
    let mut moved = Vec::new();
    for (b, i) in sites(f, 32).into_iter().rev() {
        moved.extend(f.blocks[b].instructions.drain(i..i + 2).rev());
    }
    if !moved.is_empty() {
        f.blocks[f.entry.0 as usize]
            .instructions
            .extend(moved.into_iter().rev());
    }
}

#[test]
fn hoist_total_pairs_even_with_a_zero_trip_path() {
    use memobits_ir::{BinaryOp, InstructionKind as Inst};
    let mut p = super::repeated::lower(
        "fn hot(x: i32, y: i32, n: i32) -> i32 {
        var i := 0;
        loop if i < n {
            if x.saturating_mul(y) < n { i += 1; } else { break; }
        }
        i
    }",
    );
    assert!(applicable(&p));
    apply(&mut p);
    super::verify(&p).unwrap();
    assert!(!applicable(&p));
    let f = &p.functions[0];
    assert!(f.blocks[f.entry.0 as usize]
        .instructions
        .iter()
        .any(|i| matches!(
            i.kind,
            Inst::Binary {
                op: BinaryOp::Saturating(_),
                ..
            }
        )));
}

#[test]
fn leave_traps_mutation_and_acyclic_comparisons_alone() {
    for source in [
        "fn once(x: i32, y: i32) -> bool { x < y }",
        "fn changed(var x: i32, y: i32) -> i32 { loop if x < y { x += 1; } x }",
        "fn trap(x: i32, y: i32, n: i32) -> i32 {
            var i := 0; loop if i < n { i += x / y; } i
        }",
    ] {
        assert!(!applicable(&super::repeated::lower(source)), "{source}");
    }
}
