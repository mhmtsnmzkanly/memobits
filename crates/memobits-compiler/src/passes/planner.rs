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

    // Static proxies per witness. One saved guest operation and one saved
    // encoded byte each earn one point. Assume short local indices, credit
    // no constant-size reduction (LEB widths vary), and charge one extra
    // execution of a hoisted pair on a zero-trip path. Cyclic sites get
    // credit for sixteen visits (a short loop). No profile or machine timings are used.
    fn estimate(self, p: &Program, units: usize) -> Estimate {
        let mut growth = 0;
        let mut scan_work = 0;
        let (sites, ops, bytes, extra) = match self {
            Fold => (scalar::folds(p), 2, 0, 0),
            // Credit only one removal per eligible call-free scalar function.
            Prune => (scalar::pruning_functions(p), 1, 2, 0),
            ReuseScalar => (repeated::count(p), 2, 3, 0),
            HoistInvariant => (loops::count(p), 32, 0, 2),
            Collections => (collections::count(p), 1, 2, 0),
            Buffers => {
                let (sites, scans) = buffers::counts(p);
                // A scan can touch many bytes. Credit four byte comparisons
                // (two loads, compare, branch each), none for descriptor len.
                scan_work = scans * 16;
                (sites, 1, 2, 0)
            }
            // Replace a loop call with one operation. Keep the callee.
            InlineOperation => {
                let (sites, expanding) = inline::counts(p);
                // A comparison saves one call immediate. Saturation may
                // instead need widening and clamps. Budget twelve bytes
                // of net growth (roughly six short Wasm instructions).
                growth = expanding * 13;
                (sites, 16, 1, 0)
            }
            FixedIndex => (bounds::indices(p).count(), 3, 5, 0),
            ReturnCopy => (scalar::returns(p), 1, 3, 0),
        };
        // At most MAX_UNITS witnesses. Charge a point per started
        // 128 IR units for the whole-revision rewrite and verification.
        Estimate {
            sites,
            ops: sites * ops + scan_work,
            bytes: (sites * bytes) as isize - growth as isize,
            extra: sites * extra,
            // Cap compile weight for repeated work so unrelated code
            // cannot outweigh a short loop or scan on its own.
            work: units.div_ceil(128).min(
                if scan_work > 0 || matches!(self, HoistInvariant | InlineOperation) {
                    12
                } else {
                    usize::MAX
                },
            ),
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

#[derive(Debug, Clone, Copy)]
struct Estimate {
    sites: usize,
    ops: usize,
    bytes: isize,
    extra: usize,
    work: usize,
}

impl Estimate {
    fn profitable(self) -> bool {
        self.ops as isize + self.bytes > (self.extra + self.work) as isize
    }

    fn decision(self, rule: Rule, outcome: &str) -> String {
        format!(
            "{rule:?}: {outcome} (sites={}, estimated_ops_saved={}, estimated_wasm_bytes_saved={}, extra_ops={}, compile_work={})",
            self.sites, self.ops, self.bytes, self.extra, self.work
        )
    }
}

#[derive(Debug)]
enum State {
    Inspect(Rule),
    Apply(Rule, Estimate),
    Verify(Rule, Estimate),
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

fn ir_units(p: &Program) -> usize {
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
                return units;
            }
        }
    }
    units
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
    let mut units = ir_units(input);
    if units > MAX_UNITS {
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
                let estimate = rule.estimate(&result.program, units);
                if estimate.profitable() {
                    State::Apply(rule, estimate)
                } else {
                    result.decisions.push(estimate.decision(
                        rule,
                        if estimate.sites == 0 {
                            "no eligible pattern"
                        } else {
                            "skipped: estimated savings do not exceed cost"
                        },
                    ));
                    rule.next().map_or(State::Done, State::Inspect)
                }
            }
            State::Apply(rule, estimate) => {
                if selected.is_empty() {
                    verify(input)?;
                }
                rule.transform()(result.program.to_mut());
                State::Verify(rule, estimate)
            }
            State::Verify(rule, estimate) => {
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
                result.decisions.push(estimate.decision(rule, "applied"));
                // Only pruning changes the unit count before a later rule.
                if rule == Prune {
                    units = ir_units(p);
                }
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
        assert!(ir_units(&p) > MAX_UNITS);
    }
    #[test]
    fn sparse_rewrite_declined_before_clone() {
        let source = format!(
            "fn main()->i32 {{ var x := 0; {} x }}",
            "x += 1;".repeat(250)
        );
        let p = lower(&source);
        let result = optimize(&p).unwrap();
        assert!(matches!(result.program, Cow::Borrowed(_)));
        let decision = result.decisions.last().unwrap();
        assert!(decision.contains("ReturnCopy: skipped"), "{decision}");
        assert!(decision.contains("sites=1"), "{decision}");
        assert!(
            decision.contains("estimated_wasm_bytes_saved=3"),
            "{decision}"
        );
    }

    #[test]
    fn loop_body_cost_distinguishes_one_call_at_the_same_budget() {
        let comparison = lower("fn main() -> i32 { var n := 0; loop i in 0..100 { if below(i,42) { n += 1; } } n } fn below(x:i32,y:i32) -> bool { x < y }");
        let saturating = lower("fn main() -> u32 { var n := 0u32; loop i in 0..4u32 { n = calc(n,i); } n } fn calc(x:u32,y:u32) -> u32 { x.saturating_mul(y) }");
        let small = InlineOperation.estimate(&comparison, 4096);
        let large = InlineOperation.estimate(&saturating, 4096);
        assert_eq!((small.sites, large.sites), (1, 1));
        assert!(small.profitable());
        assert!(!large.profitable());
        assert!(large.bytes < 0);
    }

    #[test]
    fn scan_credit_requires_a_repeated_search() {
        for (query, expected) in [
            ("data.len() == data.len()", false),
            ("data.starts_with(key) == data.starts_with(key)", true),
        ] {
            let p = lower(&format!(
                r#"fn main() -> i32 ! Error {{
                let key := "key";
                let data := key.concat("suffix");
                assert({query});
                Ok(42)
            }}"#
            ));
            let estimate = Buffers.estimate(&p, 4096);
            assert_eq!(estimate.sites, 1);
            assert_eq!(estimate.profitable(), expected);
        }
    }

    #[test]
    fn proven_bounds_do_not_earn_savings_twice() {
        let mut p = lower("fn main() -> i32 { let a := [20,22]; a[0] + a[1] }");
        assert_eq!(FixedIndex.estimate(&p, ir_units(&p)).sites, 2);
        fixed_indices(&mut p);
        verify(&p).unwrap();
        assert_eq!(FixedIndex.estimate(&p, ir_units(&p)).sites, 0);
        assert!(!plan(&p, usize::MAX).unwrap().contains(&FixedIndex));
    }

    #[test]
    fn tie_keeps_current_revision() {
        let p = lower("fn main()->i32 { var answer := 6; answer *= 7; answer }");
        assert!(ReturnCopy.estimate(&p, 384).profitable());
        assert!(!ReturnCopy.estimate(&p, 385).profitable());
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
