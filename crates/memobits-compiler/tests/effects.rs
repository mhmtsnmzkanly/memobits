//! M03 experiment over validated IR. No optimization consumes these flags.
use memobits_ir::{
    InstructionKind as Inst, Operand, Program, Source, TerminatorKind, UseMode, HOST_IMPORT_MODULE,
};

type Effects = u16;
const MOVE: Effects = 1;
const LOAN: Effects = 2;
const DROP: Effects = 4;
const READ: Effects = 8;
const WRITE: Effects = 16;
const ALLOC: Effects = 32;
const HOST: Effects = 64;
const TRAP: Effects = 128;
const DIVERGE: Effects = 256;
const TOP: Effects = MOVE | LOAN | DROP | READ | WRITE | ALLOC | HOST | TRAP | DIVERGE;

fn operand(op: &Operand) -> Effects {
    match op.mode {
        UseMode::Consume => MOVE,
        UseMode::Borrow | UseMode::Share => LOAN,
        UseMode::Read => 0,
    }
}

fn summarize(program: &Program) -> Vec<Effects> {
    program.validate().unwrap();
    let mut local = Vec::new();
    let mut calls = Vec::new();
    for function in &program.functions {
        let mut flags = 0;
        let mut targets = Vec::new();
        if function
            .path
            .module
            .first()
            .is_some_and(|s| s == HOST_IMPORT_MODULE)
        {
            flags = TOP;
        }
        for (index, block) in function.blocks.iter().enumerate() {
            for instruction in &block.instructions {
                let kind = &instruction.kind;
                kind.for_each_operand(|op| flags |= operand(op));
                if let Inst::Call { callee, .. } = kind {
                    flags |= TRAP; // stack exhaustion
                    match callee.source {
                        Source::Function(id) => targets.push(id.0 as usize),
                        _ => flags = TOP,
                    }
                    continue;
                }
                let e = kind.effects();
                if e.may_trap {
                    flags |= TRAP;
                }
                if e.has_host_effect {
                    flags |= TOP;
                }
                if e.reads_memory
                    || matches!(
                        kind,
                        Inst::StringView { .. }
                            | Inst::ElementAddr { .. }
                            | Inst::EnumTag { .. }
                            | Inst::FieldAddr { .. }
                            | Inst::VariantAddr { .. }
                            | Inst::Extract { .. }
                            | Inst::VariantExtract { .. }
                            | Inst::Copy { .. }
                            | Inst::Capture(_)
                    )
                {
                    flags |= READ;
                }
                if e.writes_memory {
                    flags |= WRITE | READ | DROP | MOVE;
                }
                if e.allocates {
                    flags |= ALLOC | READ | WRITE | TRAP | DROP;
                }
                if kind.loan().is_some() || matches!(kind, Inst::ClosureNew { .. }) {
                    flags |= LOAN;
                }
                if kind.is_cleanup()
                    || matches!(
                        kind,
                        Inst::Assign {
                            initialize: false,
                            ..
                        }
                    )
                {
                    flags |= DROP | READ | WRITE;
                }
            }
            let term = &block.terminator.kind;
            term.for_each_operand(|op| flags |= operand(op));
            if matches!(term, TerminatorKind::Unreachable) {
                flags |= TRAP;
            }
            // Every cycle contains at least one non-forward edge.
            if term
                .edges()
                .iter()
                .any(|edge| edge.target.0 as usize <= index)
            {
                flags |= DIVERGE;
            }
        }
        local.push(flags);
        calls.push(targets);
    }
    // Greatest fixed point for possible divergence, least for other bits.
    let mut result: Vec<_> = local.iter().map(|flags| flags | DIVERGE).collect();
    for _ in 0..=local.len() {
        let next: Vec<_> = local
            .iter()
            .zip(&calls)
            .map(|(&flags, targets)| {
                targets
                    .iter()
                    .fold(flags, |acc, &target| acc | result[target])
            })
            .collect();
        if result == next {
            return result;
        }
        result = next;
    }
    panic!("effect propagation exceeded the longest simple path");
}

fn fixture(source: &str) -> Program {
    let parsed = memobits_syntax::parse(memobits_diagnostics::SourceId(1), source);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let program =
        memobits_analysis::lower_module(&parsed.module, "fixture", &["main".into()]).unwrap();
    assert!(memobits_ownership::check_ownership(&program).is_empty());
    program
}

#[test]
fn direct_calls_propagate_cleanup_without_inventing_recursion() {
    let p = fixture(
        r#"
        fn size(s: string) -> i32 { s.len() as i32 }
        fn middle() -> i32 { let s := "a".concat("b"); size(s) }
        fn main() -> i32 { middle() }
    "#,
    );
    let result = summarize(&p);
    let main = p
        .functions
        .iter()
        .position(|f| f.path.name == "main")
        .unwrap();
    assert_eq!(
        result[main] & !LOAN,
        MOVE | DROP | READ | WRITE | ALLOC | TRAP
    );
    assert_eq!(result, summarize(&p));
}

#[test]
fn mutual_recursion_propagates_effects_to_both_members_and_caller() {
    let p = fixture(
        r#"
        fn a(x: i32) -> i32 { b(x) }
        fn b(x: i32) -> i32 {
            if x == 0 { let s := "a".concat("b"); s.len() as i32 } else { a(x - 1) }
        }
        fn main() -> i32 { a(2) }
    "#,
    );
    assert_eq!(p.functions.len(), 3);
    for flags in summarize(&p) {
        assert_eq!(flags & (ALLOC | DIVERGE | HOST), ALLOC | DIVERGE);
    }
}

#[test]
fn indirect_calls_remain_unknown_even_with_a_known_actual_argument() {
    let p = fixture(
        "
        fn inc(x: i32) -> i32 { x + 1 }
        fn apply(f: fn(i32) -> i32, x: i32) -> i32 { f(x) }
        fn main() -> i32 { apply(inc, 2) }
    ",
    );
    for (function, flags) in p.functions.iter().zip(summarize(&p)) {
        assert_eq!(flags == TOP, function.path.name != "inc");
    }
}

#[test]
fn loops_and_loans_survive_a_direct_call() {
    let p = fixture(
        "
        fn count(x: share i32) { loop i in 0..3 { x = x + 1; } }
        fn main() -> i32 { var x := 0; count(x.share()); x }
    ",
    );
    let main = p
        .functions
        .iter()
        .position(|f| f.path.name == "main")
        .unwrap();
    let expected = LOAN | DIVERGE | WRITE;
    assert_eq!(summarize(&p)[main] & expected, expected);
}

#[test]
fn both_string_append_forms_mutate_the_borrowed_buffer() {
    let p = fixture(
        r#"
        fn main() -> u32 {
            var text := "a".concat("b");
            text.push_str("c");
            assert(text.try_push_str("d"));
            text.len()
        }
        "#,
    );
    p.validate().unwrap();
    let mut count = 0;
    for inst in p
        .functions
        .iter()
        .flat_map(|f| &f.blocks)
        .flat_map(|b| &b.instructions)
    {
        if matches!(inst.kind, Inst::AppendString { .. }) {
            let e = inst.kind.effects();
            assert!(e.reads_memory && e.writes_memory && e.allocates, "{e:?}");
            count += 1;
        }
    }
    assert_eq!(count, 2);
}
