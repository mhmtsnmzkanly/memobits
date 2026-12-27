//! Ordered opt-in rewrites. Only a verified revision can reach the next rule.
use super::*;
use std::borrow::Cow;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Rule {
    Fold,
    Prune,
    ReuseScalar,
    HoistInvariant,
    Collections,
    Buffers,
    InlineOperation,
    FixedIndex,
    ReturnCopy,
}
use Rule::*;

impl Rule {
    fn next(self) -> Option<Self> {
        match self {
            Fold => Some(Prune),
            Prune => Some(ReuseScalar),
            ReuseScalar => Some(HoistInvariant),
            HoistInvariant => Some(Collections),
            Collections => Some(Buffers),
            Buffers => Some(InlineOperation),
            InlineOperation => Some(FixedIndex),
            FixedIndex => Some(ReturnCopy),
            ReturnCopy => None,
        }
    }

    fn applicable(self, p: &Program) -> bool {
        match self {
            ReuseScalar => repeated::applicable(p),
            HoistInvariant => loops::applicable(p),
            Collections => collections::applicable(p),
            Buffers => buffers::applicable(p),
            Fold => !select_scalar(p, true, false).is_empty(),
            // Removing the only reachable call can change a module's import
            // requirements. Keep the automatic policy conservative.
            Prune => scalar::can_prune_automatically(p),
            InlineOperation => inline::automatic_candidate(p),
            FixedIndex => has_fixed_index(p),
            ReturnCopy => has_return_copy(p),
        }
    }

    fn transform(self) -> Pass {
        match self {
            ReuseScalar => repeated::apply,
            HoistInvariant => loops::apply,
            Collections => collections::apply,
            Buffers => buffers::apply,
            Fold => constants,
            Prune => scalar::prune_automatically,
            InlineOperation => inline::automatic_inline,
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

/// Skip automatic rewrites on revisions above this many IR units. This is a deterministic
/// size gate, independent of machine speed and cache history.
const MAX_UNITS: usize = 250_000;

pub struct Optimization<'a> {
    pub program: Cow<'a, Program>,
    pub decisions: Vec<String>,
}

pub fn optimize(input: &Program) -> Result<Optimization<'_>, Vec<Diagnostic>> {
    let (result, _) = run(input, usize::MAX)?;
    if matches!(result.program, Cow::Borrowed(_)) {
        verify(input)?;
    }
    Ok(result)
}

/// Every changed revision passes the optimizer gates. On a complete miss
/// the backend performs ownership validation once on the unchanged input.
pub fn emit_optimized(
    input: &Program,
    output: crate::Output<'_>,
    options: &memobits_wasm::CompileOptions,
    component: bool,
    cache: Option<&mut memobits_wasm::BodyCache>,
) -> Result<(memobits_wasm::Compiled, Vec<String>), Vec<Diagnostic>> {
    let (result, _) = run(input, usize::MAX)?;
    if matches!(result.program, Cow::Borrowed(_)) {
        verify_dominance(input)?;
    }
    let abi = if component {
        memobits_wasm::ExportAbi::Component
    } else {
        memobits_wasm::ExportAbi::Package
    };
    let compiled =
        memobits_wasm::compile_core_optimized(&result.program, output, options, abi, cache)?;
    Ok((compiled, result.decisions))
}

fn within_budget(p: &Program) -> bool {
    let mut units = p.types.len().saturating_add(p.functions.len());
    for f in &p.functions {
        units = units
            .saturating_add(f.values.len())
            .saturating_add(f.locals.len());
        for block in &f.blocks {
            units = units
                .saturating_add(1)
                .saturating_add(block.instructions.len());
            if units > MAX_UNITS {
                return false;
            }
        }
    }
    units <= MAX_UNITS
}

fn run(
    input: &Program,
    mut remaining: usize,
) -> Result<(Optimization<'_>, Vec<Rule>), Vec<Diagnostic>> {
    // Detectors inspect only structurally valid instructions. Preserve the
    // backend's diagnostic format on malformed input.
    if input.validate().is_err() {
        verify(input)?;
    }
    let mut selected = Vec::new();
    let mut result = Optimization {
        program: Cow::Borrowed(input),
        decisions: vec![],
    };
    if !within_budget(input) {
        result
            .decisions
            .push("Skipped optimization: IR size limit".into());
        return Ok((result, selected));
    }
    let mut state = State::Inspect(Fold);
    loop {
        state = match state {
            State::Inspect(_) if remaining == 0 => State::Done,
            State::Inspect(rule) => {
                if rule.applicable(&result.program) {
                    State::Apply(rule)
                } else {
                    result
                        .decisions
                        .push(format!("{rule:?}: no eligible pattern"));
                    rule.next().map_or(State::Done, State::Inspect)
                }
            }
            State::Apply(rule) => {
                if selected.is_empty() {
                    verify(input)?;
                }
                rule.transform()(result.program.to_mut());
                State::Verify(rule)
            }
            State::Verify(rule) => {
                let p = &result.program;
                verify(p)?;
                if input.types != p.types
                    || input.functions.len() != p.functions.len()
                    || input
                        .functions
                        .iter()
                        .zip(&p.functions)
                        .any(|(a, b)| a.path != b.path || a.signature != b.signature)
                {
                    return Err(vec![Diagnostic::new(
                        DiagnosticCode::new(Category::StaticOperation, 900).unwrap(),
                        Severity::Error,
                        "invalid IR: optimization changed the declaration layout",
                    )]);
                }
                result.decisions.push(format!("{rule:?}: applied"));
                selected.push(rule);
                remaining -= 1;
                rule.next().map_or(State::Done, State::Inspect)
            }
            State::Done => return Ok((result, selected)),
        };
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use memobits_ir::FunctionId;
    fn plan(input: &Program, remaining: usize) -> Result<Vec<Rule>, Vec<Diagnostic>> {
        run(input, remaining).map(|(_, rules)| rules)
    }
    #[test]
    fn automatic_selection_does_not_clone_misses_or_exceed_the_size_gate() {
        let mut p = lower("fn main()->i32 { 42 }");
        assert!(matches!(optimize(&p).unwrap().program, Cow::Borrowed(_)));
        p.functions[0].values.resize(
            MAX_UNITS,
            memobits_ir::Type::Primitive(memobits_ir::Primitive::I32),
        );
        assert!(!within_budget(&p));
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
            ("fn main() -> i32 { var n := 0; loop i in 0..100 { if below(i,42) { n += 1; } } n } fn below(x:i32,y:i32) -> bool { x < y }", InlineOperation),
        ] {
            let p = lower(source);
            let chosen = plan(&p, usize::MAX).unwrap();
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
            let optimized = optimize(&p).unwrap();
            assert_eq!(after, emit(&optimized.program, crate::Output::Application(FunctionId(0)), &Default::default(), false, &[]).unwrap());
        }
    }

    #[test]
    fn decline_missing_proofs_and_reject_bad_ownership() {
        let division = lower("fn main() -> i32 { let n := 0; 42 / n }");
        assert!(!plan(&division, 5).unwrap().contains(&Fold));
        let array = lower("fn main() -> i32 { let a := [20,22]; let i := 2; a[i] }");
        assert!(!plan(&array, usize::MAX).unwrap().contains(&FixedIndex));
        let invalid = lower(
            r#"fn main() -> i32 { let s := "a".concat("b"); let moved := s; s.len() as i32 }"#,
        );
        assert!(optimize(&invalid).is_err());
        let calls =
            lower("fn main()->i32 { if true { 42 } else { helper() } } fn helper()->i32 { 1 }");
        assert!(!plan(&calls, usize::MAX).unwrap().contains(&Prune));
        assert!(plan(&lower("fn main() -> i32 { 42 }"), 5)
            .unwrap()
            .is_empty());
    }
}
