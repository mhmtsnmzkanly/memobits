//! Executable design probe. No production flag or default policy.
use super::*;
use memobits_ir::FunctionId;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Rule {
    Fold,
    Prune,
    InlineComparison,
    FixedIndex,
    ReturnCopy,
}
use Rule::*;

impl Rule {
    fn next(self) -> Option<Self> {
        match self {
            Fold => Some(Prune),
            Prune => Some(InlineComparison),
            InlineComparison => Some(FixedIndex),
            FixedIndex => Some(ReturnCopy),
            ReturnCopy => None,
        }
    }

    fn applicable(self, p: &Program) -> bool {
        match self {
            Fold => !select_scalar(p, true, false).is_empty(),
            Prune => !select_scalar(p, false, true).is_empty(),
            InlineComparison => has_inline_candidate(p),
            FixedIndex => has_fixed_index(p),
            ReturnCopy => has_return_copy(p),
        }
    }

    fn transform(self) -> Pass {
        match self {
            Fold => constants,
            Prune => dead_code,
            InlineComparison => inline_comparisons,
            FixedIndex => fixed_indices,
            ReturnCopy => return_copies,
        }
    }
}

#[derive(Debug)]
enum State {
    Inspect(Rule),
    Apply(Rule),
    Verify(Rule),
    Done,
}

// A deterministic cap on whole-program rewrites. Each detector examines
// the latest checked revision. No plan or value ID crosses revisions.
fn plan(input: &Program, mut remaining: usize) -> Result<Vec<Rule>, Vec<Diagnostic>> {
    verify(input)?;
    let mut selected = Vec::new();
    let mut candidate = None;
    let mut state = State::Inspect(Fold);
    loop {
        state = match state {
            State::Inspect(_) if remaining == 0 => State::Done,
            State::Inspect(rule) => {
                if rule.applicable(candidate.as_ref().unwrap_or(input)) {
                    State::Apply(rule)
                } else {
                    rule.next().map_or(State::Done, State::Inspect)
                }
            }
            State::Apply(rule) => {
                rule.transform()(candidate.get_or_insert_with(|| input.clone()));
                State::Verify(rule)
            }
            State::Verify(rule) => {
                verify(candidate.as_ref().unwrap())?;
                selected.push(rule);
                remaining -= 1;
                rule.next().map_or(State::Done, State::Inspect)
            }
            State::Done => return Ok(selected),
        };
    }
}

fn lower(text: &str) -> Program {
    let parsed = memobits_syntax::parse(memobits_diagnostics::SourceId(0), text);
    assert!(parsed.diagnostics.is_empty());
    memobits_analysis::lower_module(&parsed.module, "probe", &["main".into()]).unwrap()
}

#[test]
fn choose_from_current_evidence_and_replay_through_verified_emission() {
    for (source, expected) in [
        ("fn main() -> i32 { if 6 * 7 == 42 { 42 } else { 0 } }", Fold),
        ("fn main() -> i32 { if true { 42 } else { 0 } }", Prune),
        ("fn main() -> i32 { let a := [20,22]; a[0] + a[1] }", FixedIndex),
        ("fn main() -> i32 { var answer := 6; answer *= 7; answer }", ReturnCopy),
        ("fn main() -> i32 { var n := 0; loop i in 0..100 { if below(i,42) { n += 1; } } n } fn below(x:i32,y:i32) -> bool { x < y }", InlineComparison),
    ] {
        let p = lower(source);
        let chosen = plan(&p, 5).unwrap();
        assert!(chosen.contains(&expected), "{chosen:?}");
        if expected == Fold {
            assert_eq!(&chosen[..2], &[Fold, Prune]);
            assert_eq!(plan(&p, 1).unwrap(), [Fold]);
        }
        assert!(plan(&p, 0).unwrap().is_empty());
        let selected: Vec<_> = chosen.iter().map(|r| r.transform()).collect();
        let compile = |passes: &[Pass]| {
            emit(&p, crate::Output::Application(FunctionId(0)), &Default::default(), false, passes).unwrap()
        };
        let before = compile(&[]);
        let after = compile(&selected);
        println!("{chosen:?} Core bytes {} -> {}", before.bytes.len(), after.bytes.len());
        assert_eq!(after, compile(&selected));
    }
}

#[test]
fn decline_missing_proofs_and_reject_bad_ownership() {
    let division = lower("fn main() -> i32 { let n := 0; 42 / n }");
    assert!(!plan(&division, 5).unwrap().contains(&Fold));
    let array = lower("fn main() -> i32 { let a := [20,22]; let i := 2; a[i] }");
    assert!(!plan(&array, 5).unwrap().contains(&FixedIndex));
    let invalid =
        lower(r#"fn main() -> i32 { let s := "a".concat("b"); let moved := s; s.len() as i32 }"#);
    assert!(plan(&invalid, 5).is_err());
    assert!(plan(&lower("fn main() -> i32 { 42 }"), 5)
        .unwrap()
        .is_empty());
}
