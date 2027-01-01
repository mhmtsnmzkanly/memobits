//! Ordered opt-in rewrites. Only a verified revision can reach the next rule.
use super::*;
mod incremental;
pub use incremental::OptimizationCache;
use incremental::Planning;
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

// For compact, uncached revisions a single linear pass can disprove
// several rules before allocating their analysis tables. A set bit only
// permits inspection. It is never evidence for applying a transformation.
const COMPACT_UNITS: usize = 4096;
#[derive(Default)]
struct Shape {
    binary: bool,
    multiple_blocks: bool,
    collections: bool,
    buffers: bool,
    calls: bool,
    indices: bool,
}

impl Shape {
    fn inspect(program: &Program) -> Self {
        use InstructionKind as I;
        let mut shape = Self::default();
        for f in &program.functions {
            shape.multiple_blocks |= f.blocks.len() > 1;
            for inst in f.blocks.iter().flat_map(|b| &b.instructions) {
                match inst.kind {
                    I::Binary { .. } => shape.binary = true,
                    I::ListLen { .. } | I::ListCapacity { .. } => shape.collections = true,
                    I::StringLen { .. } | I::StringSearch { .. } => shape.buffers = true,
                    I::Call { .. } => shape.calls = true,
                    I::ElementAddr {
                        bounds_proven: false,
                        ..
                    } => shape.indices = true,
                    _ => {}
                }
            }
        }
        shape
    }

    // In this order the first rule that can introduce a new binary
    // operation is InlineOperation, after all binary consumers. Pruning
    // only removes blocks. Earlier rules can introduce copies.
    fn permits(&self, rule: Rule) -> bool {
        match rule {
            Fold | ReuseScalar => self.binary,
            HoistInvariant => self.binary && self.multiple_blocks,
            Collections => self.collections,
            Buffers => self.buffers,
            InlineOperation => self.calls && self.binary,
            FixedIndex => self.indices,
            Prune | ReturnCopy => true,
        }
    }
}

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
    // credit for sixteen visits (a short loop). Profiles scale dynamic costs separately.
    fn estimate(self, p: &Program, units: usize) -> Estimate {
        self.measure(&p.functions, Some(p), units)
    }

    fn pruning(p: &Program, counts: Option<&[u64]>, units: usize) -> Estimate {
        let (sites, ops, calls) = scalar::pruning_counts(p, counts);
        let mut estimate = Prune.cost(sites, 0, 0, units);
        estimate.ops = ops;
        if calls > 0 {
            // Allow for argument setup and the potential loss of a callee body.
            estimate.bytes += 12 * calls as isize;
            estimate.work = estimate.work.min(12);
        }
        estimate
    }

    fn measure(self, functions: &[Function], whole: Option<&Program>, units: usize) -> Estimate {
        let (sites, secondary) = match self {
            Fold => (scalar::folds(functions), 0),
            Prune => {
                return Self::pruning(whole.expect("pruning requires all functions"), None, units)
            }
            ReuseScalar => (repeated::count(functions), 0),
            HoistInvariant => (loops::count(functions), 0),
            Collections => (collections::count(functions), 0),
            Buffers => buffers::counts(functions),
            InlineOperation => inline::counts(whole.expect("inlining requires all functions")),
            FixedIndex => (bounds::indices(functions).count(), 0),
            ReturnCopy => (scalar::returns(functions), 0),
        };
        self.cost(
            sites,
            if self == Buffers { secondary } else { 0 },
            if self == InlineOperation {
                secondary
            } else {
                0
            },
            units,
        )
    }

    fn cost(self, sites: usize, scans: usize, expanding: usize, units: usize) -> Estimate {
        // Four comparisons at four operations each per repeated byte scan.
        let scan_work = scans * 16;
        // Saturation can require widening and clamps, for twelve net bytes.
        let growth = expanding * 13;
        let (ops, bytes, extra) = match self {
            Fold => (2, 0, 0),
            Prune | Collections | Buffers => (1, 2, 0),
            ReuseScalar => (2, 3, 0),
            HoistInvariant => (32, 0, 2),
            InlineOperation => (16, 1, 0),
            FixedIndex => (3, 5, 0),
            ReturnCopy => (1, 3, 0),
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
    emit_planned(input, output, options, component, cache, None, None)
}

/// Profile counts follow FunctionId order. Cache entries never supply executable IR.
pub fn emit_planned(
    input: &Program,
    output: crate::Output<'_>,
    options: &memobits_wasm::CompileOptions,
    component: bool,
    cache: Option<&mut memobits_wasm::BodyCache>,
    profile: Option<&[u64]>,
    incremental: Option<&mut OptimizationCache>,
) -> Result<(memobits_wasm::Compiled, Vec<String>), Vec<Diagnostic>> {
    emit_with_plan(
        input,
        output,
        options,
        component,
        cache,
        PlanInputs {
            profile,
            incremental,
            explain: false,
        },
    )
}

/// Extra detail is requested per emission, never read from project inputs
/// or persisted as a reusable proof.
pub struct PlanInputs<'a> {
    pub profile: Option<&'a [u64]>,
    pub incremental: Option<&'a mut OptimizationCache>,
    pub explain: bool,
}

pub fn emit_with_plan(
    input: &Program,
    output: crate::Output<'_>,
    options: &memobits_wasm::CompileOptions,
    component: bool,
    cache: Option<&mut memobits_wasm::BodyCache>,
    plan: PlanInputs<'_>,
) -> Result<(memobits_wasm::Compiled, Vec<String>), Vec<Diagnostic>> {
    let (result, _) = run_detailed(
        input,
        usize::MAX,
        plan.profile,
        plan.incremental,
        plan.explain,
    )?;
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
    remaining: usize,
) -> Result<(Optimization<'_>, Vec<Rule>), Vec<Diagnostic>> {
    run_planned(input, remaining, None, None)
}

fn run_planned<'a>(
    input: &'a Program,
    remaining: usize,
    profile: Option<&[u64]>,
    incremental: Option<&mut OptimizationCache>,
) -> Result<(Optimization<'a>, Vec<Rule>), Vec<Diagnostic>> {
    run_detailed(input, remaining, profile, incremental, false)
}

// Revision checks compare against the immutable input, not the previous
// rule. Report the actual checks, not an inferred number of rewrites.
fn trace_revision(p: &Program, verifier: &PassVerifier<'_>, units: usize, rule: Rule) -> String {
    use std::fmt::Write;
    let mut locations = String::new();
    let mut rechecked = 0;
    for (i, f) in p.functions.iter().enumerate() {
        if !verifier.0.reused(i) {
            if rechecked < 8 {
                let span = f.span;
                write!(
                    locations,
                    " f{i}@{}:{}..{}",
                    span.source.0, span.start, span.end
                )
                .unwrap();
            }
            rechecked += 1;
        }
    }
    format!("{rule:?} input_units={units} proof_baseline=original structural_ownership_dominance_rechecked={rechecked} reused={} first_rechecked={locations}", p.functions.len() - rechecked)
}

fn run_detailed<'a>(
    input: &'a Program,
    mut remaining: usize,
    profile: Option<&[u64]>,
    incremental: Option<&mut OptimizationCache>,
    explain: bool,
) -> Result<(Optimization<'a>, Vec<Rule>), Vec<Diagnostic>> {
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
        if explain {
            result.decisions.push(format!(
                "admission stopped at {units} IR units (limit {MAX_UNITS})"
            ));
        }
        return Ok((result, selected));
    }
    let shape = (units <= COMPACT_UNITS && incremental.is_none() && profile.is_none())
        .then(|| Shape::inspect(input));
    let mut planning = Planning::new(input, profile, incremental, &mut result.decisions);
    let mut verifier = None;
    let mut state = State::Inspect(Fold);
    loop {
        state = match state {
            State::Inspect(_) if remaining == 0 => State::Done,
            State::Inspect(rule) => {
                let estimate = if shape.as_ref().is_some_and(|s| !s.permits(rule)) {
                    rule.cost(0, 0, 0, units)
                } else {
                    planning.inspect(rule, &result.program, units)
                };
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
                    if explain {
                        result.decisions.push(format!(
                            "{rule:?} input_units={units} scope=program invalidated=none"
                        ));
                    }
                    rule.next().map_or(State::Done, State::Inspect)
                }
            }
            State::Apply(rule, estimate) => {
                if verifier.is_none() {
                    verifier = Some(PassVerifier::new(input)?);
                }
                planning.apply(rule, result.program.to_mut());
                State::Verify(rule, estimate)
            }
            State::Verify(rule, estimate) => {
                let p = &result.program;
                verifier
                    .as_mut()
                    .expect("Apply verifies the input")
                    .check(p)?;
                if !same_declarations(input, p) {
                    return Err(vec![Diagnostic::new(
                        DiagnosticCode::new(Category::StaticOperation, 900).unwrap(),
                        Severity::Error,
                        "invalid IR: optimization changed the declaration layout",
                    )]);
                }
                result.decisions.push(estimate.decision(rule, "applied"));
                if explain {
                    result.decisions.push(trace_revision(
                        p,
                        verifier.as_ref().unwrap(),
                        units,
                        rule,
                    ));
                }
                // Only pruning changes the unit count before a later rule.
                if rule == Prune {
                    units = ir_units(p);
                }
                selected.push(rule);
                remaining -= 1;
                rule.next().map_or(State::Done, State::Inspect)
            }
            State::Done => {
                planning.report(&mut result.decisions);
                return Ok((result, selected));
            }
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
    fn compact_threshold_matches_cold_and_warm_full_analysis() {
        // Build actual validated revisions. Measure the two padding
        // shapes instead of depending on a particular lowering of assertions.
        let source = |padding: &str| lower(&format!("fn main() -> i32 {{ {padding} 6 * 7 }}"));
        let base = ir_units(&source(""));
        let plain = ir_units(&source("assert(true);")) - base;
        let cmp = ir_units(&source("assert(1 == 1);")) - base;
        let mut cache = OptimizationCache::default();
        for target in [4095, 4096, 4097, 4096, 4095] {
            let extra = target - base;
            let comparisons = (0..=extra / cmp)
                .find(|n| (extra - n * cmp) % plain == 0)
                .unwrap();
            let padding = "assert(true);".repeat((extra - comparisons * cmp) / plain)
                + &"assert(1 == 1);".repeat(comparisons);
            let p = source(&padding);
            assert_eq!(ir_units(&p), target);
            let (cold, rules) = run_detailed(&p, usize::MAX, None, None, true).unwrap();
            for _ in 0..2 {
                let (warm, expected) =
                    run_detailed(&p, usize::MAX, None, Some(&mut cache), true).unwrap();
                assert_eq!(rules, expected);
                assert_eq!(cold.program, warm.program);
                assert_eq!(cold.decisions, &warm.decisions[..warm.decisions.len() - 1]);
            }
        }
    }

    #[test]
    fn compact_plans_match_full_inspection() {
        for source in [
            "fn main() -> i32 { 42 }",
            "fn main() -> i32 { if 6 * 7 == 42 { 42 } else { 0 } }",
            "fn main() -> i32 { let a := [20,22]; a[0] + a[1] }",
            "fn main() -> i32 { var n := 0; loop i in 0..100 { if below(i,42) { n += 1; } } n } fn below(x:i32,y:i32) -> bool { x < y }",
            r#"fn main() -> u32 { let s := "abc".concat("xyz"); s.len() + s.len() }"#,
        ] {
            let p = lower(source);
            assert!(ir_units(&p) <= COMPACT_UNITS);
            let (compact, rules) = run_detailed(&p, usize::MAX, None, None, true).unwrap();
            let mut cache = OptimizationCache::default();
            let (full, expected) = run_detailed(&p, usize::MAX, None, Some(&mut cache), true).unwrap();
            assert_eq!(rules, expected);
            assert_eq!(compact.program, full.program);
            assert_eq!(compact.decisions, &full.decisions[..full.decisions.len()-1]);
        }
        let empty = Shape::inspect(&lower("fn main() -> i32 { 42 }"));
        for rule in [
            Fold,
            ReuseScalar,
            HoistInvariant,
            Collections,
            Buffers,
            InlineOperation,
            FixedIndex,
        ] {
            assert!(!empty.permits(rule));
        }
    }

    #[test]
    fn edited_program_reuses_only_matching_evidence() {
        let mut cache = OptimizationCache::default();
        let mut previous_size = None;
        for value in [1, 2] {
            let p = lower(&format!(
                "fn same(x:i32,y:i32)->bool {{ (x < y) == (x < y) }}
                 fn main()->i32 {{ if same(1,2) {{ {value} + 40 }} else {{ 0 }} }}"
            ));
            let expected = optimize(&p).unwrap();
            let (actual, _) = run_planned(&p, usize::MAX, None, Some(&mut cache)).unwrap();
            assert_eq!(actual.program, expected.program);
            assert_eq!(
                &actual.decisions[..expected.decisions.len()],
                expected.decisions.as_slice()
            );
            if value == 2 {
                let stats = actual.decisions.last().unwrap();
                assert!(!stats.contains(": 0 hits"));
                assert!(!stats.contains(", 0 misses"));
            }
            let mut bytes = cache.encode();
            // Replacing a same-shape function retires the previous generation.
            if let Some(size) = previous_size {
                assert_eq!(bytes.len(), size);
            }
            previous_size = Some(bytes.len());
            cache = OptimizationCache::decode(&bytes).unwrap();
            bytes[10] ^= 1;
            assert!(OptimizationCache::decode(&bytes).is_none());
        }
    }

    #[test]
    fn replay_query_positions_matches_static_plan() {
        let p = lower(
            r#"fn main() -> i32 ! Error {
            let key := "key";
            let data := key.concat("suffix");
            assert(data.starts_with(key) == data.starts_with(key));
            Ok(42)
        }"#,
        );
        let expected = optimize(&p).unwrap();
        let mut cache = OptimizationCache::default();
        run_planned(&p, usize::MAX, None, Some(&mut cache)).unwrap();
        let mut restored = OptimizationCache::decode(&cache.encode()).unwrap();
        let (actual, rules) = run_planned(&p, usize::MAX, None, Some(&mut restored)).unwrap();
        assert!(rules.contains(&Buffers));
        assert_eq!(actual.program, expected.program);
    }

    #[test]
    fn profile_changes_cost_without_invalidating_cached_evidence() {
        let p = lower("fn main()->i32 { 40 + 2 }");
        let mut cache = OptimizationCache::default();
        for (calls, selected) in [(0, false), (u64::MAX, true)] {
            let (_, rules) = run_planned(&p, 1, Some(&[calls]), Some(&mut cache)).unwrap();
            assert_eq!(rules.contains(&Fold), selected);
        }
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
    fn prune_dead_numeric_calls_even_in_a_cold_large_revision() {
        let p = lower(
            "fn main()->i32 { if false { let x := helper(1.0); x as i32 } else { 42 } }
            fn helper(x:f64)->f64 { let (a,b) := pair(x); a + b }
            fn pair(x:f64)->(f64,f64) { let values := [x,x]; (values[0], values[1]) }",
        );
        let counts = vec![0; p.functions.len()];
        let estimate = Rule::pruning(&p, Some(&counts), 4096);
        assert!(estimate.profitable());
        assert_eq!(estimate.ops, 0);
        let (result, rules) = run_planned(&p, usize::MAX, Some(&counts), None).unwrap();
        assert!(rules.contains(&Prune));
        assert_eq!(calls_in_main(&result.program), 0);
        let compile = |program| {
            emit(
                program,
                crate::Output::Application(FunctionId(0)),
                &Default::default(),
                false,
                &[],
            )
            .unwrap()
        };
        assert!(compile(&result.program).bytes.len() < compile(&p).bytes.len());
    }

    fn calls_in_main(p: &Program) -> usize {
        p.functions
            .iter()
            .find(|f| f.path.name == "main")
            .unwrap()
            .blocks
            .iter()
            .flat_map(|b| &b.instructions)
            .filter(|inst| matches!(inst.kind, InstructionKind::Call { .. }))
            .count()
    }

    #[test]
    fn prune_rechecks_transitive_dependencies_after_edits() {
        let mut cache = OptimizationCache::default();
        for (body, remaining) in [
            ("1", 0),
            ("let xs: List<i32> = [1,2]; xs.len() as i32", 1),
            ("let text := \"static\"; text.len() as i32", 1),
            ("2", 0),
        ] {
            let p = lower(&format!(
                "fn main()->i32 {{ if true {{ 42 }} else {{ helper() }} }}
                fn helper()->i32 {{ leaf() }} fn leaf()->i32 {{ {body} }}"
            ));
            let (warm, _) = run_planned(&p, usize::MAX, None, Some(&mut cache)).unwrap();
            assert_eq!(warm.program, optimize(&p).unwrap().program);
            assert_eq!(calls_in_main(&warm.program), remaining);
            cache = OptimizationCache::decode(&cache.encode()).unwrap();
        }
    }

    #[test]
    fn prune_keeps_reachable_calls_and_dynamic_traps() {
        let p = lower(
            "fn main()->i32 { if true { choose(false) } else { trap(0) } }
            fn choose(flag:bool)->i32 { if flag { 42 } else { trap(0) } }
            fn trap(n:i32)->i32 { 42 / n }",
        );
        let (result, rules) = run_planned(&p, 1, None, None).unwrap();
        assert_eq!(rules, [Prune]);
        assert_eq!(calls_in_main(&result.program), 1);
        // Pruning can renumber SSA values, but the dynamic branch and
        // its trapping call must survive.
        let chooser = &result.program.functions[1];
        assert!(chooser.blocks.iter().any(|b| matches!(
            b.terminator.kind,
            memobits_ir::TerminatorKind::Branch { .. }
        )));
        assert!(chooser
            .blocks
            .iter()
            .flat_map(|b| &b.instructions)
            .any(|op| matches!(op.kind, InstructionKind::Call { .. })));
        assert_eq!(result.program.functions[2], p.functions[2]);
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
        assert!(plan(&lower("fn main() -> i32 { 42 }"), 5)
            .unwrap()
            .is_empty());
    }
}
