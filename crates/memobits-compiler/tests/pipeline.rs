use memobits_compiler::{passes, Output};
use memobits_diagnostics::SourceId;
use memobits_ir::{FunctionId, Program};

fn lower(source: &str) -> Program {
    let parsed = memobits_syntax::parse(SourceId(9), source);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    memobits_analysis::lower_module(&parsed.module, "fixture", &["main".into()]).unwrap()
}

fn emit(
    program: &Program,
    selection: &[passes::Pass],
) -> Result<memobits_wasm::Compiled, Vec<memobits_diagnostics::Diagnostic>> {
    passes::emit(
        program,
        Output::Application(FunctionId(0)),
        &Default::default(),
        false,
        selection,
    )
}

#[test]
fn empty_and_identity_pipelines_preserve_output_and_trap_sites() {
    for source in [
        "fn main() -> i32 { 6 * 7 }",
        "fn main() -> i32 { let n := 0; 42 / n }",
        "fn main() -> i32 { var n := 0; loop i in 0..7 { if i == 2 { continue; } n += 7; } n }",
        "fn main() -> i32 { let s := \"a\".concat(\"b\"); if s.len() == 2 { 42 } else { 0 } }",
        "fn main() -> i32 { let x := 6; let y := if x > 2 { x } else { 0 }; y * 7 }",
    ] {
        let p = lower(source);
        let baseline = memobits_compiler::emit(
            &p,
            Output::Application(FunctionId(0)),
            &Default::default(),
            false,
        )
        .unwrap();
        let identity: passes::Pass = |_| {};
        for result in [emit(&p, &[]), emit(&p, &[identity, identity])] {
            let result = result.unwrap();
            assert_eq!(baseline.bytes, result.bytes);
            assert_eq!(baseline.trap_sites, result.trap_sites);
        }
    }
}

#[test]
fn invalid_input_or_intermediate_revision_stops_the_pipeline() {
    let stop: passes::Pass = |_| panic!("invalid revision reached next pass");
    let invalid =
        lower("fn main() -> i32 { let s := \"a\".concat(\"b\"); let moved := s; s.len() as i32 }");
    assert_eq!(
        emit(&invalid, &[]).err().unwrap(),
        emit(&invalid, &[stop]).err().unwrap()
    );
    let p = lower("fn main() -> i32 { 6 * 7 }");
    let original = p.clone();
    for corrupt in [
        (|p: &mut Program| p.functions[0].span.start = usize::MAX) as passes::Pass,
        |p| {
            *p = lower(
                "fn main() -> i32 { let s := \"a\".concat(\"b\"); let moved := s; s.len() as i32 }",
            )
        },
    ] {
        assert!(emit(&p, &[corrupt, stop]).is_err());
        assert_eq!(p, original);
    }
    let reversed: passes::Pass = |p| p.functions[0].blocks[0].instructions.reverse();
    let errors = emit(&p, &[reversed, stop]).err().unwrap();
    assert_eq!(errors[0].code.to_string(), "BE001");
    assert_eq!(p, original);
}

#[test]
fn local_assignments_and_trapping_operations_are_not_discardable() {
    let p = lower("fn main() -> i32 { var n := 6; n = n * 7; n }");
    let instructions = &p.functions[0].blocks[0].instructions;
    assert!(instructions.iter().any(passes::discardable));
    for instruction in instructions {
        if !matches!(instruction.kind, memobits_ir::InstructionKind::Constant(_)) {
            assert!(!passes::discardable(instruction));
        }
    }
}

#[test]
fn manual_pass_cannot_change_a_nested_export_layout_under_the_same_id() {
    let input = lower(
        "type Leaf { n: i32 } type Envelope { item: Leaf } fn main(x: Envelope)->Envelope { x }",
    );
    let alter: passes::Pass = |p| {
        *p = lower(
            "type Leaf { n: i64 } type Envelope { item: Leaf } fn main(x: Envelope)->Envelope { x }",
        );
    };
    let mut changed = input.clone();
    alter(&mut changed);
    assert_eq!(input.functions[0].signature, changed.functions[0].signature);
    assert_ne!(input.types, changed.types);
    memobits_wasm::validate_input(&changed).unwrap();

    let exports = std::collections::BTreeMap::from([("echo".into(), FunctionId(0))]);
    let errors = passes::emit(
        &input,
        Output::Library(&exports),
        &Default::default(),
        false,
        &[alter, |_| {
            panic!("changed declaration reached the next pass")
        }],
    )
    .err()
    .unwrap();
    assert_eq!(
        errors[0].message,
        "invalid IR: optimization changed the declaration layout"
    );
}

#[test]
fn a_pass_cannot_redirect_an_entry_to_another_function_of_the_same_type() {
    let program = lower("fn main() -> i32 { 42 } fn other() -> i32 { 7 }");
    let exports = std::collections::BTreeMap::from([("run".into(), FunctionId(0))]);
    for output in [
        Output::Application(FunctionId(0)),
        Output::Library(&exports),
    ] {
        let errors = passes::emit(
            &program,
            output,
            &Default::default(),
            false,
            &[|p| p.functions.swap(0, 1)],
        )
        .err()
        .unwrap();
        assert!(errors[0].message.contains("export identity"));
    }
}

#[test]
fn malformed_closure_targets_and_capture_counts_report_errors_before_emission() {
    let p = lower("fn main() -> i32 { let x := 42; let f := fn() -> i32 { x }; f() }");
    for invalid_target in [true, false] {
        let mut corrupt = p.clone();
        let (id, captures) = corrupt
            .functions
            .iter_mut()
            .flat_map(|f| &mut f.blocks)
            .flat_map(|b| &mut b.instructions)
            .find_map(|i| match &mut i.kind {
                memobits_ir::InstructionKind::ClosureNew { function, captures } => {
                    Some((function, captures))
                }
                _ => None,
            })
            .unwrap();
        if invalid_target {
            *id = FunctionId(u32::MAX);
        } else {
            captures.push(captures[0]);
        }
        let errors = emit(&corrupt, &[|_| panic!("invalid closure reached a pass")])
            .err()
            .unwrap();
        assert!(
            errors.iter().any(|d| d.message.contains("closure")),
            "{errors:?}"
        );
    }
}

#[test]
fn scalar_passes_reduce_literals_and_prune_only_unreachable_traps() {
    let both = &[passes::constants as passes::Pass, passes::dead_code];
    for source in [
        "fn main() -> i32 { 6 * 7 }",
        "fn main() -> i32 { if true { 42 } else { 41 } }",
        "fn main() -> i32 { let n := 0; if 6 * 7 == 42 { 42 } else { 1 / n } }",
    ] {
        let p = lower(source);
        let baseline = emit(&p, &[]).unwrap();
        let optimized = emit(&p, both).unwrap();
        assert!(optimized.bytes.len() < baseline.bytes.len(), "{source}");
        assert!(optimized.trap_sites.is_empty(), "{source}");
    }
    let p = lower("fn main() -> i32 { let n := 0; if true { 1 / n } else { 42 } }");
    let result = emit(&p, both).unwrap();
    assert!(!result.trap_sites.is_empty());
}

#[test]
fn selecting_scalar_passes_skips_unchanged_programs() {
    let local = lower("fn main() -> i32 { let n := 6; n * 7 }");
    assert!(passes::select_scalar(&local, true, true).is_empty());
    let branch = lower("fn main() -> i32 { if true { 42 } else { 41 } }");
    assert_eq!(passes::select_scalar(&branch, true, true).len(), 1);
    let arithmetic = lower("fn main() -> i32 { 6 * 7 }");
    assert_eq!(passes::select_scalar(&arithmetic, true, true).len(), 2);
    assert!(passes::select_scalar(&arithmetic, false, true).is_empty());
}

#[test]
fn loop_comparisons_inline_without_duplicating_operands_or_changing_exports() {
    let program = lower("fn main() -> i32 { var total := 0; loop i in 0..1000 { if below(i,42) { total += 1; } } total } fn below(x:i32,y:i32) -> bool { x < y }");
    assert!(passes::has_inline_candidate(&program));
    let mut imported = program.clone();
    imported.functions[1].path.module = vec![
        memobits_ir::HOST_IMPORT_MODULE.into(),
        "memobits:package:comparison".into(),
    ];
    assert!(!passes::has_inline_candidate(&imported));
    let baseline = emit(&program, &[]).unwrap();
    let optimized = emit(&program, &[passes::inline_comparisons]).unwrap();
    assert!(optimized.bytes.len() <= baseline.bytes.len());
    // Reachability drops the now unused helper. Its two i32 parameters
    // each reserve a location but neither needs a run-time guard.
    let mut sites = optimized.trap_sites;
    sites.extend([program.functions[1].span; 2]);
    assert_eq!(sites, baseline.trap_sites);
    let mut rewritten = program.clone();
    passes::inline_comparisons(&mut rewritten);
    assert!(!passes::has_inline_candidate(&rewritten));
    assert_eq!(rewritten.functions[1], program.functions[1]);
    assert_eq!(rewritten.functions[0].values, program.functions[0].values);
    for source in [
        "fn main() -> i32 { if below(1,2) { 42 } else { 0 } } fn below(x:i32,y:i32) -> bool { x < y }",
        "fn main() -> i32 { loop i in 0..42 { if below(i,2) { return i; } } 0 } fn below(x:i32,y:i32) -> bool { below(x,y) }",
        "fn main() -> i32 { loop i in 0..42 { if below(i,2) { return i; } } 0 } fn below(x:i32,y:i32) -> bool { x / y < 42 }",
    ] {
        assert!(!passes::has_inline_candidate(&lower(source)));
    }
}

#[test]
fn fixed_indices_require_a_live_local_proof_even_at_the_backend_boundary() {
    use memobits_ir::{Constant, InstructionKind};
    let mut p = lower("fn main() -> i32 { let a := [20,22]; a[0] + a[1] }");
    assert!(passes::has_fixed_index(&p));
    let baseline = emit(&p, &[]).unwrap();
    let result = emit(&p, &[passes::fixed_indices]).unwrap();
    assert!(result.bytes.len() < baseline.bytes.len());
    assert_eq!(result.trap_sites.len() + 2, baseline.trap_sites.len());
    passes::fixed_indices(&mut p);
    let block = &mut p.functions[0].blocks[0];
    let at = block
        .instructions
        .iter()
        .position(|inst| {
            matches!(
                inst.kind,
                InstructionKind::ElementAddr {
                    bounds_proven: true,
                    ..
                }
            )
        })
        .unwrap();
    for n in ["-1", "2", "4294967296"] {
        let mut stale = p.clone();
        stale.functions[0].blocks[0].instructions[at - 1].kind =
            InstructionKind::Constant(Constant::Integer(n.into()));
        let errors = emit(&stale, &[]).unwrap_err();
        assert!(errors
            .iter()
            .any(|d| d.message.contains("invalid fixed array bounds proof")));
    }
    for source in [
        "fn main() -> i32 { let a := [20,22]; let n := 1; a[n] }",
        "fn main() -> i32 { let a := [20,22]; let n := 2; a[n] }",
        "fn main() -> i32 { let a := [20,22]; let n := -1; a[n] }",
    ] {
        let dynamic = lower(source);
        assert!(!passes::has_fixed_index(&dynamic));
        assert_eq!(
            emit(&dynamic, &[]).unwrap().bytes,
            emit(&dynamic, &[passes::fixed_indices]).unwrap().bytes
        );
    }
}

#[test]
fn raw_array_proof_rejects_stale_or_unrepresentable_definitions() {
    use memobits_ir::{Constant, InstructionKind, Primitive, Type};
    let mut p = lower("fn main() -> i32 { let a := [42; 256]; a[1] }");
    passes::fixed_indices(&mut p);
    let f = &mut p.functions[0];
    let (b, at) = f
        .blocks
        .iter()
        .enumerate()
        .find_map(|(b, block)| {
            block
                .instructions
                .iter()
                .position(|inst| {
                    matches!(
                        inst.kind,
                        InstructionKind::ElementAddr {
                            bounds_proven: true,
                            ..
                        }
                    )
                })
                .map(|at| (b, at))
        })
        .unwrap();
    let block = &mut f.blocks[b];
    let index = block.instructions[at - 1].output.unwrap();
    block.instructions[at - 1].kind = InstructionKind::Constant(Constant::Integer("200".into()));
    f.values[index.0 as usize] = Type::Primitive(Primitive::I8);
    assert!(!passes::has_fixed_index(&p));
    assert!(p
        .validate()
        .unwrap_err()
        .iter()
        .any(|e| e.message.contains("bounds proof")));
    p.functions[0].values[index.0 as usize] = Type::Primitive(Primitive::I32);
    assert!(passes::has_fixed_index(&p));
    p.functions[0].blocks[b].instructions[at - 1].output = None;
    assert!(!passes::has_fixed_index(&p));
}

#[test]
fn scalar_return_copy_preserves_traps_and_excludes_owners() {
    let p = lower("fn main() -> i32 { var answer := 6; answer *= 7; answer }");
    assert!(passes::has_return_copy(&p));
    let baseline = emit(&p, &[]).unwrap();
    let optimized = emit(&p, &[passes::return_copies]).unwrap();
    // Check the IR saving directly. The backend independently removes
    // the matching temporary even when the IR pass is disabled.
    let mut forwarded = p.clone();
    passes::return_copies(&mut forwarded);
    assert!(!passes::has_return_copy(&forwarded));
    assert_eq!(
        forwarded.functions[0].values.len() + 1,
        p.functions[0].values.len()
    );
    assert_eq!(optimized.bytes, baseline.bytes);
    assert_eq!(optimized.trap_sites, baseline.trap_sites);
    for source in [
        "fn main() -> i32 { let s := \"a\".concat(\"b\"); let n := s.len() as i32; n }",
        "fn main() -> i32 { let a := [42]; let n := a[0]; n }",
        "fn main() -> i32 { let x := 6; x * 7 }",
    ] {
        let program = lower(source);
        assert!(!passes::has_return_copy(&program));
        assert_eq!(
            emit(&program, &[]).unwrap(),
            emit(&program, &[passes::return_copies]).unwrap()
        );
    }
}

#[test]
fn both_export_plans_emit_core_modules_before_packaging() {
    use memobits_wasm::{compile_core, ExportAbi};
    let program = lower("fn main() -> i32 { let divisor := 0; 42 / divisor }");
    let entry = FunctionId(0);
    let exports = std::collections::BTreeMap::from([("answer".to_owned(), entry)]);
    let options = Default::default();
    for library in [false, true] {
        let roots = || {
            if library {
                Output::Library(&exports)
            } else {
                Output::Application(entry)
            }
        };
        let baseline = compile_core(&program, roots(), &options, ExportAbi::Bare).unwrap();
        assert!(!baseline.trap_sites.is_empty());
        for (component, abi) in [(false, ExportAbi::Package), (true, ExportAbi::Component)] {
            let planned = compile_core(&program, roots(), &options, abi).unwrap();
            let emitted = memobits_compiler::emit(&program, roots(), &options, component).unwrap();
            assert!(emitted.bytes.starts_with(b"\0asm\x01\0\0\0"));
            assert_eq!(planned.bytes, emitted.bytes);
            assert_eq!(baseline.trap_sites, emitted.trap_sites);
        }
    }
}

#[test]
fn heap_results_invalidate_dependent_callers_across_unchanged_signatures() {
    use memobits_ir::VerificationCache;
    // Keep all callers before the edit so their source coordinates stay fixed.
    let prefix = r#"
        fn independent() -> i32 { 42 }
        fn size() -> i32 { let s := forward(); s.len() as i32 }
        fn forward() -> string { let s := make(); s }
        fn make() -> string "#;
    let literal = lower(&format!(r#"{prefix}{{ "ab" }}"#));
    let heap = lower(&format!(r#"{prefix}{{ let s := "a".concat("b"); s }}"#));
    for (before, after) in [(&literal, &heap), (&heap, &literal)] {
        let mut cache = VerificationCache::new(before);
        cache.validate(before).unwrap();
        let changed = after.heap_strings();
        let initial = before.heap_strings();
        let index = |name: &str| {
            before
                .functions
                .iter()
                .position(|f| f.path.name == name)
                .unwrap()
        };
        assert!(initial[index("forward")] != changed[index("forward")]);
        assert_eq!(
            before.functions[index("size")],
            after.functions[index("size")]
        );
        let expected = after.validate();
        assert_eq!(cache.validate(after).map(|_| ()), expected);
        assert!(cache.reused(index("independent")));
        assert!(!cache.reused(index("size")));
        assert!(!cache.reused(index("forward")));
    }
}
