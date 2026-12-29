use super::*;
use memobits_compiler::incremental::Session;

#[test]
fn shifts_relocate_nested_operands_types_and_traps_in_both_directions() {
    let project = project();
    let path = project.modules[0].path.clone();
    let graph = PackageGraph::declared_with_overrides(
        project,
        BTreeMap::from([(path.clone(), String::new())]),
    )
    .unwrap();
    let compilation = graph.compilation();
    let mut session = Session::default();
    for (prefix, gap, moved) in [
        ("", "", 0),
        ("// π 🌙\r\n", "\r\n// π\n", 2),
        ("", "\n", 2),
        ("", "", 1),
    ] {
        let text = format!("{prefix}type Row {{ n:i32 }} fn div(r:Row)->i32 {{ 84 / r.n }} {gap}fn main()->i32 {{ let r := Row {{ n:2 }}; div(r) }}");
        let sources = BTreeMap::from([(path.clone(), text.clone())]);
        let request = || Request {
            compilation: &compilation,
            target: Target::Application,
            sources: &sources,
        };
        let cold = request().check();
        let program = cold.program.as_ref().unwrap();
        let output = || Output::Application(FunctionId(1));
        for component in [false, true] {
            let options = memobits_wasm::CompileOptions::default();
            let expected = emit(program, output(), &options, component).unwrap();
            let actual = session
                .compile(request(), output(), options, component)
                .unwrap();
            assert_eq!(actual, &expected);
            assert!(actual
                .trap_sites
                .iter()
                .any(|s| &text[s.start..s.end] == "84 / r.n"));
            if !component {
                assert_eq!(session.reuse.relocated_functions, moved);
                assert!(!session.reuse.artifact);
            }
        }
        let revision = session.check(request());
        assert!(revision.resolution() == &cold.resolution);
        assert_eq!(revision.program().unwrap(), program);
        assert_eq!(revision.editor_diagnostics(), cold.editor_diagnostics());
    }
}

#[test]
fn repeated_invalid_checks_never_expose_the_repair_baseline_or_artifact() {
    let project = project();
    let path = project.modules[0].path.clone();
    let graph = PackageGraph::declared_with_overrides(
        project,
        BTreeMap::from([(path.clone(), String::new())]),
    )
    .unwrap();
    let compilation = graph.compilation();
    let mut session = Session::default();
    for (body, valid, repair) in [
        ("40", true, false),
        ("(", false, false),
        ("false", false, false),
        ("false", false, false),
        ("41", true, true),
        ("1 / 0", false, false),
        ("41", true, true),
    ] {
        let text = format!("fn value()->i32 {{ {body} }} fn main()->i32 {{ value()+1 }}");
        let sources = BTreeMap::from([(path.clone(), text)]);
        let request = || Request {
            compilation: &compilation,
            target: Target::Application,
            sources: &sources,
        };
        let cold = request().check();
        let output = || Output::Application(FunctionId(1));
        let options = memobits_wasm::CompileOptions::default();
        let expected = cold
            .program
            .as_ref()
            .map_err(Clone::clone)
            .and_then(|p| emit(p, output(), &options, false));
        assert_eq!(expected.is_ok(), valid);
        assert_eq!(
            session.compile(request(), output(), options, false),
            expected.as_ref().map_err(Clone::clone)
        );
        assert!(!session.reuse.artifact);
        assert_eq!(session.reuse.repaired, repair);
        let warm = session.check(request());
        assert_eq!(warm.program(), cold.program.as_ref().map_err(Vec::as_slice));
        assert_eq!(warm.editor_diagnostics(), cold.editor_diagnostics());
    }
}

#[test]
fn growing_scalar_rebuilds_one_body_and_relocates_only_the_suffix() {
    let project = project();
    let path = project.modules[0].path.clone();
    let graph = PackageGraph::declared_with_overrides(
        project,
        BTreeMap::from([(path.clone(), String::new())]),
    )
    .unwrap();
    let compilation = graph.compilation();
    let mut session = Session::default();
    for (round, n) in [41, 100, 41].into_iter().enumerate() {
        let text = format!("fn fixed()->i32 {{ 1 }} fn h0()->i32 {{ {n} }} fn h1(n:i32)->i32 {{ 84 / n }} fn main()->i32 {{ h1(h0()+fixed()) }}");
        let sources = BTreeMap::from([(path.clone(), text)]);
        let request = || Request {
            compilation: &compilation,
            target: Target::Application,
            sources: &sources,
        };
        let cold = request().check();
        let warm = session.check(request());
        assert_eq!(warm.program().unwrap(), cold.program.as_ref().unwrap());
        if round > 0 {
            assert_eq!(session.reuse.relocated_functions, 2);
            assert_eq!(session.reuse.checked_bodies, 3);
        }
        let options = memobits_wasm::CompileOptions::default();
        let output = || Output::Application(FunctionId(3));
        let expected = emit(cold.program.as_ref().unwrap(), output(), &options, false).unwrap();
        assert!(!expected.trap_sites.is_empty());
        assert_eq!(
            session
                .compile(request(), output(), options, false)
                .unwrap(),
            &expected
        );
    }
}

#[test]
fn shifts_with_generated_helpers_retry_with_fresh_registrations() {
    for producer in [
        "fn make(x:i32)->i32 { let f := fn(y:i32)->i32 => y+x; f(1) }",
        r#"fn make(x:i32)->i32 { "abc{x}".len() as i32 }"#,
    ] {
        let project = project();
        let path = project.modules[0].path.clone();
        let graph = PackageGraph::declared_with_overrides(
            project,
            BTreeMap::from([(path.clone(), String::new())]),
        )
        .unwrap();
        let compilation = graph.compilation();
        let mut session = Session::default();
        for prefix in ["", "// 🌙\r\n", ""] {
            let text = format!("{prefix}{producer} fn main()->i32 {{ make(41) }}");
            let sources = BTreeMap::from([(path.clone(), text)]);
            let request = || Request {
                compilation: &compilation,
                target: Target::Application,
                sources: &sources,
            };
            let cold = request().check();
            let warm = session.check(request());
            assert_eq!(warm.program().unwrap(), cold.program.as_ref().unwrap());
            assert_eq!(warm.editor_diagnostics(), cold.editor_diagnostics());
            assert_eq!(session.reuse.relocated_functions, 0);
        }
    }
}

#[test]
fn copied_default_spans_and_changed_suffixes_require_fresh_lowering() {
    let project = project();
    let path = project.modules[0].path.clone();
    let graph = PackageGraph::declared_with_overrides(
        project,
        BTreeMap::from([(path.clone(), String::new())]),
    )
    .unwrap();
    let compilation = graph.compilation();
    let mut session = Session::default();
    for (prefix, divisor) in [("", 2), ("// π\r\n", 2), ("", 3)] {
        let text = format!("fn n()->i32 {{ {divisor} }} fn div(x:i32 = n())->i32 {{ 84 / x }} {prefix}fn main()->i32 {{ div() }}");
        let sources = BTreeMap::from([(path.clone(), text)]);
        let request = || Request {
            compilation: &compilation,
            target: Target::Application,
            sources: &sources,
        };
        let cold = request().check();
        let warm = session.check(request());
        assert_eq!(warm.program().unwrap(), cold.program.as_ref().unwrap());
        assert_eq!(warm.editor_diagnostics(), cold.editor_diagnostics());
        assert_eq!(session.reuse.relocated_functions, 0);
    }
}

#[test]
fn raw_parse_limit_evicts_an_old_entry_without_changing_semantics() {
    let project = project();
    let path = project.modules[0].path.clone();
    let graph = PackageGraph::declared_with_overrides(
        project,
        BTreeMap::from([(path.clone(), String::new())]),
    )
    .unwrap();
    let compilation = graph.compilation();
    let mut session = Session::default();
    let limit = 1024 * 1024;
    let prefix = "fn main()->i32 { 42 } // Δ";
    for (index, (length, hits)) in [
        (limit - 1, 0),
        (limit - 1, 1),
        (limit, 0),
        (limit, 0),
        (limit - 1, 0),
        (limit - 1, 1),
    ]
    .into_iter()
    .enumerate()
    {
        let text = format!("{prefix}{}", "x".repeat(length - prefix.len()));
        let sources = BTreeMap::from([(path.clone(), text)]);
        let request = || Request {
            compilation: &compilation,
            target: Target::Application,
            sources: &sources,
        };
        let fresh = request().check();
        let warm = session.check(request());
        assert!(warm.resolution() == &fresh.resolution);
        assert_eq!(warm.program().unwrap(), fresh.program.as_ref().unwrap());
        assert_eq!(session.reuse.modules, hits);
        assert_eq!(session.reuse.semantic, index > 0);
    }
}

#[test]
fn broad_edits_borrow_only_independent_bodies_from_the_verified_revision() {
    let project = project();
    let path = project.modules[0].path.clone();
    let graph = PackageGraph::declared_with_overrides(
        project,
        BTreeMap::from([(path.clone(), String::new())]),
    )
    .unwrap();
    let compilation = graph.compilation();
    let mut session = Session::default();
    for (suffix, hits, repaired) in [
        ("", 0, false),
        ("fn broken()->i32 { false }", 0, false),
        ("fn added()->i32 { 7 }", 1, true),
        ("", 1, false),
    ] {
        let text = format!("fn stable()->i32 {{ 42 }} fn main()->i32 {{ stable() }} {suffix}");
        let sources = BTreeMap::from([(path.clone(), text)]);
        let request = || Request {
            compilation: &compilation,
            target: Target::Application,
            sources: &sources,
        };
        let fresh = request().check();
        let warm = session.check(request());
        assert_eq!(
            warm.program(),
            fresh.program.as_ref().map_err(Vec::as_slice)
        );
        assert_eq!(warm.editor_diagnostics(), fresh.editor_diagnostics());
        assert_eq!(session.reuse.checked_bodies, hits);
        assert_eq!(session.reuse.repaired, repaired);
    }
}

#[test]
fn independent_fallback_rejects_alias_changes_and_duplicate_spans() {
    let project = project();
    let path = project.modules[0].path.clone();
    let sources = BTreeMap::from([(
        path,
        "fn stable()->i32 { 42 } fn main()->i32 { stable() }".to_owned(),
    )]);
    let graph = PackageGraph::declared_with_overrides(project, sources.clone()).unwrap();
    let compilation = graph.compilation();
    let request = || Request {
        compilation: &compilation,
        target: Target::Application,
        sources: &sources,
    };
    let old = request().check();
    let attempt = |current: &Resolution| {
        memobits_analysis::relower_independent_bodies(
            &compilation.project,
            &old.resolution,
            current,
            old.program.as_ref().unwrap(),
        )
    };
    let mut current = request().resolve();
    assert_eq!(attempt(&current).unwrap().1, 1);
    current
        .module_packages
        .insert("main".into(), "another".into());
    assert!(attempt(&current).is_none());
    let mut current = request().resolve();
    current
        .module_namespaces
        .insert("main".into(), "another".into());
    assert!(attempt(&current).is_none());
    let mut current = request().resolve();
    let items = &mut current.modules.get_mut("main").unwrap().syntax.items;
    items[1].span = items[0].span;
    assert!(attempt(&current).is_none());
}

#[test]
fn multiple_edits_relocate_between_bodies_and_repair_against_the_verified_revision() {
    let project = project();
    let path = project.modules[0].path.clone();
    let graph = PackageGraph::declared_with_overrides(
        project,
        BTreeMap::from([(path.clone(), String::new())]),
    )
    .unwrap();
    let compilation = graph.compilation();
    let mut session = Session::default();
    for (first, second, moved, repair) in [
        ("2", "840 / x", 0, false),
        ("200", "12345", 1, false),
        ("2", "840 / x", 1, false),
        ("2000", "false", 0, false),
        ("2000", "84 / x", 2, true),
    ] {
        let text = format!("fn first()->i32 {{ {first} }} fn middle(n:i32)->i32 {{ 42 / n }} fn second(x:i32)->i32 {{ {second} }} fn main()->i32 {{ second(first()) / first() + middle(first()) }}");
        let sources = BTreeMap::from([(path.clone(), text.clone())]);
        let request = || Request {
            compilation: &compilation,
            target: Target::Application,
            sources: &sources,
        };
        let fresh = request().check();
        let warm = session.check(request());
        assert_eq!(
            warm.program(),
            fresh.program.as_ref().map_err(Vec::as_slice)
        );
        assert_eq!(warm.editor_diagnostics(), fresh.editor_diagnostics());
        assert_eq!(session.reuse.relocated_functions, moved);
        assert_eq!(session.reuse.repaired, repair);
        assert_eq!(fresh.program.is_err(), second == "false");
        if let Ok(program) = &fresh.program {
            if moved > 0 {
                assert_eq!(session.reuse.checked_bodies, 2);
            }
            let output = || Output::Application(FunctionId(3));
            let options = memobits_wasm::CompileOptions::default();
            let expected = emit(program, output(), &options, false).unwrap();
            let actual = session
                .compile(request(), output(), options, false)
                .unwrap();
            assert_eq!(actual, &expected);
            // The first two edits cancel before main but change its trap index.
            for expression in ["42 / n", "second(first()) / first()"]
                .into_iter()
                .chain(second.contains('/').then_some(second))
            {
                assert!(actual
                    .trap_sites
                    .iter()
                    .any(|site| &text[site.start..site.end] == expression));
            }
        }
    }
}

#[test]
fn shifted_signature_default_or_dependency_changes_refuse_the_whole_relocation() {
    let project = project();
    let path = project.modules[0].path.clone();
    let graph = PackageGraph::declared_with_overrides(
        project,
        BTreeMap::from([(path.clone(), String::new())]),
    )
    .unwrap();
    let compilation = graph.compilation();
    let original = "fn second(x:i32)->i32 { x + 1 }";
    for changed in [
        "fn second(x:i32)->bool { true }",
        "fn second(x:i32 = 3)->i32 { x + 100 }",
        "fn second(x:i32)->i32 { x + first() }",
    ] {
        let mut session = Session::default();
        for (first, second) in [(2, original), (200, changed), (2, original)] {
            let text = format!(
                "fn first()->i32 {{ {first} }} {second} fn main()->i32 {{ second(first()) }}"
            );
            let sources = BTreeMap::from([(path.clone(), text)]);
            let request = || Request {
                compilation: &compilation,
                target: Target::Application,
                sources: &sources,
            };
            let fresh = request().check();
            let warm = session.check(request());
            assert_eq!(
                warm.program(),
                fresh.program.as_ref().map_err(Vec::as_slice)
            );
            assert_eq!(warm.editor_diagnostics(), fresh.editor_diagnostics());
            assert_eq!(fresh.program.is_err(), second.contains("->bool"));
            assert_eq!(session.reuse.relocated_functions, 0);
        }
    }
}

#[test]
fn a_changed_signature_rechecks_callers_and_keeps_only_closed_scalar_bodies() {
    let project = project();
    let path = project.modules[0].path.clone();
    let graph = PackageGraph::declared_with_overrides(
        project,
        BTreeMap::from([(path.clone(), String::new())]),
    )
    .unwrap();
    let compilation = graph.compilation();
    let mut session = Session::default();
    for (prefix, ty, call, hits, invalid) in [
        ("", "i32", "producer()", 0, false),
        ("// 📦\r\n", "i64", "producer()", 0, true),
        ("// 📦\r\n", "i64", "producer() as i32", 1, false),
        ("fn added()->bool { true } ", "i32", "producer()", 1, false),
        ("", "i32", "producer()", 2, false),
    ] {
        let text = format!("{prefix}fn producer()->{ty} {{ 2 }} fn per_item(n:i32)->i32 {{ if n < 0 {{ 0 }} else {{ 84 / n }} }} fn main()->i32 {{ per_item({call}) }}");
        let sources = BTreeMap::from([(path.clone(), text.clone())]);
        let request = || Request {
            compilation: &compilation,
            target: Target::Application,
            sources: &sources,
        };
        let cold = request().check();
        let warm = session.check(request());
        assert!(warm.resolution() == &cold.resolution);
        assert_eq!(warm.program(), cold.program.as_ref().map_err(Vec::as_slice));
        assert_eq!(warm.editor_diagnostics(), cold.editor_diagnostics());
        assert_eq!(cold.program.is_err(), invalid);
        assert_eq!(session.reuse.relocated_functions, hits);
        assert_eq!(session.reuse.checked_bodies, hits);
        if let Ok(program) = &cold.program {
            let entry = program
                .functions
                .iter()
                .position(|f| f.path.name == "main")
                .unwrap();
            let output = || Output::Application(FunctionId(entry as u32));
            for component in [false, true] {
                let options = memobits_wasm::CompileOptions::default();
                let expected = emit(program, output(), &options, component).unwrap();
                let actual = session
                    .compile(request(), output(), options, component)
                    .unwrap();
                assert_eq!(actual, &expected);
                assert!(actual
                    .trap_sites
                    .iter()
                    .any(|site| text.get(site.start..site.end) == Some("84 / n")));
            }
        }
    }
}

#[test]
fn late_signature_edits_relocate_a_trap_after_an_unchanged_prefix_and_repair() {
    let project = project();
    let path = project.modules[0].path.clone();
    let graph = PackageGraph::declared_with_overrides(
        project,
        BTreeMap::from([(path.clone(), String::new())]),
    )
    .unwrap();
    let compilation = graph.compilation();
    let mut session = Session::default();
    let narrow = "fn producer(x:i32)->i32 { x }";
    let wide = "fn producer(x:i32)->i64 { x as i64 }";
    let call = "producer(fixed())";
    let cast = "producer(fixed()) as i32";
    for (round, (helper, caller, valid, repaired)) in [
        (narrow, call, true, false),
        (wide, cast, true, false),
        (narrow, call, true, false),
        (wide, call, false, false),
        (wide, cast, true, true),
        (narrow, call, true, false),
    ]
    .into_iter()
    .enumerate()
    {
        let text = format!(
            "fn fixed()->i32 {{ 2 }} {helper} fn per_item(n:i32)->i32 {{ 84 / n }} \
             fn main()->i32 {{ per_item({caller}) }}"
        );
        let sources = BTreeMap::from([(path.clone(), text.clone())]);
        let request = || Request {
            compilation: &compilation,
            target: Target::Application,
            sources: &sources,
        };
        let cold = request().check();
        let warm = session.check(request());
        assert!(warm.resolution() == &cold.resolution);
        assert_eq!(warm.program(), cold.program.as_ref().map_err(Vec::as_slice));
        assert_eq!(warm.editor_diagnostics(), cold.editor_diagnostics());
        assert_eq!(cold.program.is_ok(), valid);
        assert_eq!(session.reuse.repaired, repaired);
        if valid && round != 0 {
            assert_eq!(session.reuse.checked_bodies, 2);
            assert_eq!(session.reuse.relocated_functions, 1);
            assert_eq!(session.reuse.structural_functions, 2);
            assert_eq!(session.reuse.ownership_functions, 2);
        }
        let output = || Output::Application(FunctionId(3));
        for component in [false, true] {
            let options = memobits_wasm::CompileOptions::default();
            let expected = cold
                .program
                .as_ref()
                .map_err(Clone::clone)
                .and_then(|p| emit(p, output(), &options, component));
            assert_eq!(expected.is_ok(), valid);
            let actual = session.compile(request(), output(), options, component);
            assert_eq!(actual, expected.as_ref().map_err(Clone::clone));
            if let Ok(artifact) = actual {
                assert!(artifact
                    .trap_sites
                    .iter()
                    .any(|site| text.get(site.start..site.end) == Some("84 / n")));
            }
        }
    }
}

#[test]
fn independent_translation_rejects_a_foreign_or_empty_operand_at_a_valid_offset() {
    let project = project();
    let path = project.modules[0].path.clone();
    let sources = BTreeMap::from([(
        path.clone(),
        "fn main()->i32 { let n := 2; 84 / n }".to_owned(),
    )]);
    let graph = PackageGraph::declared_with_overrides(project, sources.clone()).unwrap();
    let compilation = graph.compilation();
    let cold = Request {
        compilation: &compilation,
        target: Target::Application,
        sources: &sources,
    }
    .check();
    let original = &cold.program.as_ref().unwrap().functions[0];
    let mut dest = original.span;
    dest.start += 7;
    dest.end += 7;
    for foreign in [true, false] {
        let mut candidate = original.clone();
        let mut changed = false;
        for block in &mut candidate.blocks {
            for inst in &mut block.instructions {
                inst.kind.for_each_operand_mut(|operand| {
                    if let Some(span) = &mut operand.span {
                        if !changed {
                            assert!(
                                original.span.start <= span.start && span.end <= original.span.end
                            );
                            if foreign {
                                span.source.0 += 1;
                            } else {
                                span.end = span.start;
                            }
                            changed = true;
                        }
                    }
                });
            }
        }
        assert!(changed);
        assert!(candidate.try_relocate(dest, |_| None).is_none());
    }
}

#[test]
fn shifted_ownership_errors_preserve_labels_and_repair_at_a_new_offset() {
    let project = project();
    let path = project.modules[0].path.clone();
    let graph = PackageGraph::declared_with_overrides(
        project,
        BTreeMap::from([(path.clone(), String::new())]),
    )
    .unwrap();
    let compilation = graph.compilation();
    let mut session = Session::default();
    let mut original_start = None;
    // Reading a after the move fails availability. Reading its earlier borrow
    // instead keeps the loan live across the move and adds secondary labels.
    for (value, read) in [(1, "b"), (10, "a"), (100, "view"), (1000, "b")] {
        let text = format!(
            r#"fn stable()->i32 {{ {value} }} fn main()->i32 {{ let a := "x".concat("y"); let view := a.borrow(); let b := a; {read}.len() as i32 }}"#
        );
        let start = text.find("fn main").unwrap();
        let sources = BTreeMap::from([(path.clone(), text)]);
        let request = || Request {
            compilation: &compilation,
            target: Target::Application,
            sources: &sources,
        };
        let cold = request().check();
        let warm = session.check(request());
        assert!(warm.resolution() == &cold.resolution);
        assert_eq!(warm.program(), cold.program.as_ref().map_err(Vec::as_slice));
        assert_eq!(warm.editor_diagnostics(), cold.editor_diagnostics());
        assert_eq!(warm.program().is_ok(), read == "b");
        match warm.program() {
            Ok(program) => {
                assert_eq!(program.functions[1].span.start, start);
                if let Some(previous) = original_start.replace(start) {
                    assert!(start > previous);
                }
            }
            Err(errors) => {
                assert!(errors.iter().any(|error| {
                    error.code.category() == Category::Borrow
                        && error.span.is_some_and(|span| span.start >= start)
                        && (read != "view"
                            || error.labels.iter().any(|label| label.span.start >= start))
                }));
            }
        }
    }
}
