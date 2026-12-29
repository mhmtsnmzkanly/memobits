//! A client without a filesystem project, CLI, runtime or editor dependency.
use memobits_compiler::{backend_options, emit, Output, Request};
use memobits_diagnostics::{Category, Diagnostic};
use memobits_ir::FunctionId;
use memobits_project::{Manifest, Module, PackageGraph, Project};
use memobits_resolve::{Resolution, Target};
use std::collections::BTreeMap;

fn project() -> Project {
    Project {
        manifest_path: "virtual/project.toml".into(),
        source_root: "virtual/src".into(),
        manifest: Manifest::parse("[package]\nname='virtual'\n[host.cli]\nentry='main::main'\n")
            .unwrap(),
        modules: vec![Module {
            name: "main".into(),
            path: "virtual/src/main.mb".into(),
        }],
    }
}

// The pre-extraction editor path is the oracle for ordered errors and spans.
fn original(project: &Project, resolution: &Resolution) -> Vec<Diagnostic> {
    if !resolution.diagnostics.is_empty() {
        return resolution.diagnostics.clone();
    }
    let mut errors = memobits_analysis::check_resolved_types(project, resolution);
    if errors.is_empty() {
        return match memobits_analysis::lower_resolved(project, resolution) {
            Ok(program) => memobits_ownership::check_ownership(&program),
            Err(errors) => errors,
        };
    }
    if let Err(recovered) = memobits_analysis::lower_resolved_for_check(
        project,
        resolution,
        memobits_ownership::check_ownership,
    ) {
        errors.extend(
            recovered
                .into_iter()
                .filter(|d| d.code.category() == Category::Borrow),
        );
    }
    errors
}

#[test]
fn in_memory_revisions_keep_editor_diagnostics_and_emit_only_valid_programs() {
    let project = project();
    let path = project.modules[0].path.clone();
    let graph = PackageGraph::declared_with_overrides(
        project,
        BTreeMap::from([(path.clone(), "fn main() {}".into())]),
    )
    .unwrap();
    let compilation = graph.compilation();
    for (index, text) in [
        "fn main(",
        "fn main() -> i32 { true }",
        "fn main() { let a := \"x\".concat(\"\"); let b := a; a.len(); }",
        "fn bad() -> i32 { true } fn main() { let a := \"x\".concat(\"\"); let b := a; a.len(); }",
        "fn main() { let text := \"x\".concat(\"\"); let values := [text; 2]; }",
        "fn main() -> i32 { 42 }",
    ]
    .into_iter()
    .enumerate()
    {
        let sources = BTreeMap::from([(path.clone(), text.into())]);
        let checked = Request {
            compilation: &compilation,
            target: Target::Application,
            sources: &sources,
        }
        .check();
        let errors = checked.editor_diagnostics();
        assert_eq!(errors, original(&compilation.project, &checked.resolution));
        if index == 3 {
            assert!(errors.iter().any(|d| d.code.category() == Category::Borrow));
            assert!(errors.iter().any(|d| d.code.category() == Category::Type));
        }
        if index == 4 {
            assert!(memobits_analysis::check_resolved_types(
                &compilation.project,
                &checked.resolution
            )
            .is_empty());
            assert!(errors.iter().any(|d| d.code.to_string() == "TE017"));
        }
        if index < 5 {
            assert!(!errors.is_empty());
            assert!(checked.program.is_err());
        } else {
            assert!(errors.is_empty());
            let program = checked.program.unwrap();
            let exports = BTreeMap::from([("main".to_owned(), FunctionId(0))]);
            let options = backend_options(&compilation.project, &program, &exports).unwrap();
            let wasm = emit(
                &program,
                Output::Application(FunctionId(0)),
                &options,
                false,
            )
            .unwrap();
            assert!(wasm.bytes.starts_with(b"\0asm"));
        }
    }
}

#[test]
fn editor_layout_diagnostics_follow_the_revision_without_emitting() {
    let project = project();
    let path = project.modules[0].path.clone();
    let mut sources = BTreeMap::from([(path.clone(), String::new())]);
    let graph = PackageGraph::declared_with_overrides(project, sources.clone()).unwrap();
    let compilation = graph.compilation();
    let mut session = memobits_compiler::incremental::Session::default();
    let mixed = "type Bucket { items: List<u32>, tag: array<u32, 2> }\n\
                 fn main() -> i32 { let b := Bucket { items: [], tag: [0; 2] }; b.items.len() as i32 }";
    let callback = "fn inc(n: i32) -> i32 { n + 1 }\n\
                    fn main() -> i32 { let r := { op: inc, base: 41 }; r.op(r.base) }";
    let overflow = "type Bucket { items: List<u32>, tag: array<u64, 536870912> }\nfn main() {}";
    for (source, invalid) in [
        (overflow.to_owned(), true),
        (format!("// shifted 🌙\r\n{overflow}"), true),
        (mixed.to_owned(), false),
        (callback.to_owned(), false),
        (overflow.to_owned(), true),
        (mixed.to_owned(), false),
    ] {
        sources.insert(path.clone(), source.clone());
        let request = || Request {
            compilation: &compilation,
            target: Target::Application,
            sources: &sources,
        };
        let cold = request().check();
        let program = cold.program.as_ref().unwrap();
        let errors = cold.editor_diagnostics();
        for _ in 0..2 {
            assert_eq!(session.check(request()).editor_diagnostics(), errors);
        }
        assert!(session.reuse.semantic);
        assert!(!session.reuse.artifact);
        let main = program
            .functions
            .iter()
            .position(|f| f.path.name == "main")
            .unwrap();
        let output = Output::Application(FunctionId(main as u32));
        let encoded = emit(program, output, &Default::default(), false);
        if invalid {
            assert_eq!(encoded.unwrap_err(), errors);
            assert_eq!(errors.len(), 1);
            assert_eq!(errors[0].code.to_string(), "LE900");
            let span = errors[0].span.unwrap();
            assert_eq!(span.source, cold.resolution.modules["main"].id);
            assert!(source[span.start..span.end].contains("Bucket"));
            assert!(errors[0].message.contains("overflows"));
        } else {
            assert!(errors.is_empty(), "{errors:?}");
            encoded.unwrap();
        }
    }
}

#[test]
fn trap_and_operand_spans_follow_the_exact_utf8_revision() {
    let project = project();
    let path = project.modules[0].path.clone();
    let graph = PackageGraph::declared_with_overrides(
        project,
        BTreeMap::from([(path.clone(), "fn main() {}".into())]),
    )
    .unwrap();
    let compilation = graph.compilation();
    for prefix in ["// π\r\n", "// longer revision 🌙\n\n"] {
        let text = format!("{prefix}fn main() -> i32 {{ let n := 2; 84 / n }}");
        let sources = BTreeMap::from([(path.clone(), text.clone())]);
        let checked = Request {
            compilation: &compilation,
            target: Target::Application,
            sources: &sources,
        }
        .check();
        let program = checked.program.unwrap();
        let source = &checked.resolution.modules["main"];
        assert_eq!(source.text, text);
        let slice = |span: memobits_diagnostics::Span| {
            assert_eq!(span.source, source.id);
            text.get(span.start..span.end)
                .expect("UTF-8 range inside the current revision")
        };
        let mut operands = 0;
        for function in &program.functions {
            slice(function.span);
            for local in &function.locals {
                slice(local.span);
            }
            for block in &function.blocks {
                let mut check_operand = |op: &memobits_ir::Operand| {
                    if let Some(span) = op.span {
                        slice(span);
                        operands += 1;
                    }
                };
                for instruction in &block.instructions {
                    if let Some(span) = instruction.span {
                        slice(span);
                    }
                    instruction.kind.for_each_operand(&mut check_operand);
                }
                if let Some(span) = block.terminator.span {
                    slice(span);
                }
                block.terminator.kind.for_each_operand(check_operand);
            }
        }
        assert!(operands > 0);
        for component in [false, true] {
            let artifact = emit(
                &program,
                Output::Application(FunctionId(0)),
                &Default::default(),
                component,
            )
            .unwrap();
            let locations = artifact
                .trap_sites
                .into_iter()
                .map(slice)
                .collect::<Vec<_>>();
            assert!(locations.contains(&"84 / n"), "{locations:?}");
        }
    }
}

#[test]
fn incremental_revisions_preserve_diagnostics_and_invalidate_artifacts() {
    use memobits_compiler::incremental::Session;
    let mut project = project();
    let path = project.modules[0].path.clone();
    let helper = std::path::PathBuf::from("virtual/src/helper.mb");
    project.modules.push(Module {
        name: "helper".into(),
        path: helper.clone(),
    });
    let mut sources = BTreeMap::from([
        (
            path.clone(),
            "use helper::value; fn main() -> i32 { value() }".to_string(),
        ),
        (helper.clone(), "pub fn value() -> i32 { 42 }".to_string()),
    ]);
    let graph = PackageGraph::declared_with_overrides(project, sources.clone()).unwrap();
    let compilation = graph.compilation();
    let mut session = Session::default();
    for (round, body) in [
        "pub fn value() -> i32 { 42 }",
        "pub fn value() -> i32 { 43 }",
        "pub fn value() -> i32 { true }",
        "pub fn value(",
        "pub fn value() -> i32 { let a := \"x\".concat(\"y\"); let b := a; a.len() as i32 }",
        "pub fn value() -> i32 { 42 }",
    ]
    .iter()
    .enumerate()
    {
        sources.insert(helper.clone(), body.to_string());
        let request = || Request {
            compilation: &compilation,
            target: Target::Application,
            sources: &sources,
        };
        let cold = request().check();
        let warm = session.check(request());
        assert_eq!(warm.editor_diagnostics(), cold.editor_diagnostics());
        assert_eq!(warm.program(), cold.program.as_ref().map_err(Vec::as_slice));
        assert!(!session.reuse.semantic);
        if round == 1 {
            assert!(session.reuse.modules >= 1);
            assert!(session.reuse.local_edit);
            assert!(session.reuse.structural_functions >= 1);
            assert!(session.reuse.ownership_functions >= 1);
        }
        let options = memobits_wasm::CompileOptions::default();
        let Ok(program) = &cold.program else {
            assert!(session
                .compile(
                    request(),
                    Output::Application(FunctionId(0)),
                    options,
                    false
                )
                .is_err());
            continue;
        };
        let entry = program
            .functions
            .iter()
            .position(|f| f.path.name == "main")
            .unwrap();
        let output = || Output::Application(FunctionId(entry as u32));
        let expected = emit(program, output(), &options, false).unwrap();
        assert_eq!(
            session
                .compile(request(), output(), options, false)
                .unwrap(),
            &expected
        );
        assert!(!session.reuse.artifact);
        assert_eq!(
            session
                .compile(request(), output(), options, false)
                .unwrap(),
            &expected
        );
        assert!(session.reuse.artifact && session.reuse.semantic);
        assert_eq!(
            session.compile(request(), output(), options, true).unwrap(),
            &emit(program, output(), &options, true).unwrap()
        );
        assert!(!session.reuse.artifact);
        session
            .compile(request(), output(), options, false)
            .unwrap();
        assert!(!session.reuse.artifact);
        let different = memobits_wasm::CompileOptions {
            fixed_heap_pages: Some(1),
            ..options
        };
        assert_eq!(
            session
                .compile(request(), output(), different, false)
                .unwrap(),
            &emit(program, output(), &different, false).unwrap()
        );
        assert!(!session.reuse.artifact);
    }
    let tests = Request {
        compilation: &compilation,
        target: Target::Test,
        sources: &sources,
    };
    assert!(session.check(tests).program().is_ok());
    assert!(!session.reuse.semantic);
}

#[test]
fn resource_edits_and_deletion_are_visible_on_parse_hits() {
    let mut project = project();
    let dir =
        std::env::temp_dir().join(format!("memobits-embedded-revision-{}", std::process::id()));
    std::fs::create_dir(&dir).unwrap();
    // Match Project::load even when the temporary root is a symlink or
    // Windows gives the opened resource a verbatim path prefix.
    let dir = dir.canonicalize().unwrap();
    std::fs::create_dir(dir.join("src")).unwrap();
    project.manifest_path = dir.join("project.toml");
    project.source_root = dir.join("src");
    project.modules[0].path = project.source_root.join("main.mb");
    let sources = BTreeMap::from([(
        project.modules[0].path.clone(),
        "fn main() -> u32 { embed_bytes(\"tag.bin\").len() }".to_owned(),
    )]);
    let file = dir.join("tag.bin");
    std::fs::write(&file, b"a").unwrap();
    let graph = PackageGraph::declared_with_overrides(project, sources.clone()).unwrap();
    let compilation = graph.compilation();
    let request = || Request {
        compilation: &compilation,
        target: Target::Application,
        sources: &sources,
    };
    let mut session = memobits_compiler::incremental::Session::default();
    let first = session.check(request()).program().unwrap().clone();
    std::fs::write(&file, b"b").unwrap();
    let edited = session.check(request()).program().unwrap();
    assert_ne!(edited, &first);
    assert_eq!(edited, &request().check().program.unwrap());
    assert!(session.reuse.modules > 0 && !session.reuse.semantic);
    std::fs::remove_file(&file).unwrap();
    assert!(session.check(request()).program().is_err());
    assert!(!session.reuse.semantic);
    std::fs::remove_dir(dir.join("src")).unwrap();
    std::fs::remove_dir(dir).unwrap();
}

#[test]
fn changed_bodies_reuse_only_independent_checked_ir() {
    let project = project();
    let path = project.modules[0].path.clone();
    let mut sources = BTreeMap::from([(path.clone(), String::new())]);
    let graph = PackageGraph::declared_with_overrides(project, sources.clone()).unwrap();
    let compilation = graph.compilation();
    let mut session = memobits_compiler::incremental::Session::default();
    let mut check = |source: String, expected: usize, moved: usize, valid: bool| {
        sources.insert(path.clone(), source);
        let request = || Request {
            compilation: &compilation,
            target: Target::Application,
            sources: &sources,
        };
        let cold = request().check();
        let revision = session.check(request());
        assert_eq!(
            revision.program(),
            cold.program.as_ref().map_err(Vec::as_slice)
        );
        assert_eq!(revision.editor_diagnostics(), cold.editor_diagnostics());
        assert_eq!(revision.program().is_ok(), valid);
        assert_eq!(session.reuse.checked_bodies, expected);
        assert_eq!(session.reuse.relocated_functions, moved);
        if let Ok(program) = cold.program {
            let entry = program
                .functions
                .iter()
                .position(|f| f.path.name == "main")
                .unwrap();
            let output = || Output::Application(FunctionId(entry as u32));
            let options = memobits_wasm::CompileOptions::default();
            let expected = emit(&program, output(), &options, false).unwrap();
            assert_eq!(
                session
                    .compile(request(), output(), options, false)
                    .unwrap(),
                &expected
            );
        }
    };
    let prefix =
        "fn sum(n: i32) -> i32 { var i := 0; var s := 0; loop if i < n { s += i; i += 1; } s }";
    check(
        format!("{prefix} fn main() -> i32 {{ sum(8) }}"),
        0,
        0,
        true,
    );
    check(
        format!("{prefix} fn main() -> i32 {{ sum(10) }}"),
        1,
        0,
        true,
    );
    check(
        format!("{prefix} fn main() -> i32 {{ sum(true) }}"),
        0,
        0,
        false,
    );
    check(
        format!("{prefix} fn main() -> i32 {{ sum(11) }}"),
        1,
        0,
        true,
    );
    check(
        format!(" {prefix} fn main() -> i32 {{ sum(11) }}"),
        2,
        2,
        true,
    );
    // Removing the leading space moves sum. The changed caller needs typing.
    check(
        format!("{prefix} fn main() -> i32 {{ sum(12) }}"),
        1,
        1,
        true,
    );
    check(
        format!(
            "{} fn main() -> i32 {{ sum(12) }}",
            prefix.replace("s += i", "s -= i")
        ),
        1,
        0,
        true,
    );
    check(
        format!("{prefix} fn main() -> i32 {{ 1 / 0 }}"),
        0,
        0,
        false,
    );
}

#[test]
fn measure_repeated_edits() {
    let project = project();
    let path = project.modules[0].path.clone();
    let mut sources = BTreeMap::from([(path.clone(), String::new())]);
    let graph = PackageGraph::declared_with_overrides(project, sources.clone()).unwrap();
    let compilation = graph.compilation();
    let functions=(0..256).map(|i| format!("fn add{i}(n: i32) -> i32 {{ var j := 0; var s := n; loop if j < 12 {{ s += j; j += 1; }} s + {i} }}\n")).collect::<String>();
    let mut session = memobits_compiler::incremental::Session::default();
    let mut cold = Vec::new();
    let mut warm = Vec::new();
    for turn in 0..22 {
        sources.insert(
            path.clone(),
            format!("{functions}fn main() -> i32 {{ add1({turn}) }}"),
        );
        let request = || Request {
            compilation: &compilation,
            target: Target::Application,
            sources: &sources,
        };
        let now = std::time::Instant::now();
        let checked = request().check().program.unwrap();
        let c = now.elapsed().as_micros();
        let now = std::time::Instant::now();
        let incremental = session.check(request()).program().unwrap();
        let w = now.elapsed().as_micros();
        assert_eq!(&checked, incremental);
        if turn > 0 {
            assert_eq!(session.reuse.checked_bodies, 256);
            cold.push(c);
            warm.push(w);
        }
    }
    cold.sort();
    warm.sort();
    println!("cold {} incremental {} us", cold[10], warm[10]);
}

#[test]
fn isolated_edit_preserves_aggregate_callers_and_rejects_new_errors() {
    let project = project();
    let path = project.modules[0].path.clone();
    let mut sources = BTreeMap::from([(path.clone(), String::new())]);
    let graph = PackageGraph::declared_with_overrides(project, sources.clone()).unwrap();
    let compilation = graph.compilation();
    let mut session = memobits_compiler::incremental::Session::default();
    for (expression, hit, valid) in [
        ("n + 1", false, true),
        ("n - 1", true, true),
        ("1 / 0", false, false),
        ("n + 2", true, true),
        ("false", false, false),
    ] {
        let text=format!("fn value(n: i32) -> i32 {{ {expression} }} fn main() -> i32 {{ let s := \"x\".concat(\"y\"); value(s.len() as i32) }}");
        sources.insert(path.clone(), text);
        let request = || Request {
            compilation: &compilation,
            target: Target::Application,
            sources: &sources,
        };
        let checked = request().check();
        let inc = session.check(request());
        assert_eq!(
            inc.program(),
            checked.program.as_ref().map_err(Vec::as_slice)
        );
        assert_eq!(inc.editor_diagnostics(), checked.editor_diagnostics());
        assert_eq!(inc.program().is_ok(), valid);
        assert_eq!(session.reuse.local_edit, hit);
    }
}

#[test]
fn body_edits_preserve_checked_callers_and_wasm_locations() {
    let project = project();
    let path = project.modules[0].path.clone();
    let mut sources = BTreeMap::from([(path.clone(), String::new())]);
    let graph = PackageGraph::declared_with_overrides(project, sources.clone()).unwrap();
    let compilation = graph.compilation();
    let mut session = memobits_compiler::incremental::Session::default();
    let prefix = "fn bump(x:i32)->i32 { x+1 } fn run(x:i32)->i32 { bump(x) }";
    for (i, body) in ["run(21)", "run(41)", "run(401)", "run(true)", "run(42)"]
        .iter()
        .enumerate()
    {
        sources.insert(
            path.clone(),
            format!("{prefix} fn main()->i32 {{ {body} }}"),
        );
        let request = || Request {
            compilation: &compilation,
            target: Target::Application,
            sources: &sources,
        };
        let cold = request().check();
        let revision = session.check(request());
        assert_eq!(
            revision.program(),
            cold.program.as_ref().map_err(Vec::as_slice)
        );
        assert_eq!(revision.editor_diagnostics(), cold.editor_diagnostics());
        if i == 1 || i == 2 {
            assert_eq!(session.reuse.checked_bodies, 2);
        }
        let Ok(program) = cold.program else {
            assert_eq!(i, 3);
            continue;
        };
        let output = || Output::Application(FunctionId(2));
        let options = memobits_wasm::CompileOptions::default();
        assert_eq!(
            session
                .compile(request(), output(), options, false)
                .unwrap(),
            &emit(&program, output(), &options, false).unwrap()
        );
        if i == 1 || i == 2 {
            assert_eq!(session.reuse.wasm_functions, 2);
        }
    }
}

#[test]
fn restored_bodies_track_static_data_traps_and_heap_policy() {
    use memobits_wasm::{compile_core, compile_core_cached, BodyCache, CompileOptions, ExportAbi};
    let project = project();
    let path = project.modules[0].path.clone();
    let mut sources = BTreeMap::from([(path.clone(), String::new())]);
    let graph = PackageGraph::declared_with_overrides(project, sources.clone()).unwrap();
    let compilation = graph.compilation();
    let mut cache = BodyCache::default();
    for (literal, op, fixed_heap_pages) in [
        ("x", "+ ", None),
        ("z", "+ ", None),
        ("z", "/ ", None),
        ("z", "/ ", Some(2)),
    ] {
        sources.insert(path.clone(),format!(r#"fn value(n:i32)->i32 {{ 42 {op} n }} fn main()->i32 {{ let s := "{literal}".concat("end"); value(s.len() as i32) }}"#));
        let program = Request {
            compilation: &compilation,
            target: Target::Application,
            sources: &sources,
        }
        .check()
        .program
        .unwrap();
        let options = CompileOptions {
            fixed_heap_pages,
            ..Default::default()
        };
        let output = || Output::Application(FunctionId(1));
        let cold = compile_core(&program, output(), &options, ExportAbi::Package).unwrap();
        for restored in [false, true] {
            let warm = compile_core_cached(
                &program,
                output(),
                &options,
                ExportAbi::Package,
                Some(&mut cache),
            )
            .unwrap();
            assert_eq!(cold.bytes, warm.bytes);
            assert_eq!(cold.trap_sites, warm.trap_sites);
            if restored {
                assert_eq!(cache.hits(), 2);
            } else if fixed_heap_pages.is_some() {
                assert_eq!(cache.hits(), 0);
            }
            let mut bytes = cache.snapshot([1; 32]).unwrap();
            assert!(BodyCache::from_trusted_snapshot(&bytes, [2; 32]).is_none());
            cache = BodyCache::from_trusted_snapshot(&bytes, [1; 32]).unwrap();
            bytes[42] ^= 1;
            assert!(BodyCache::from_trusted_snapshot(&bytes, [1; 32]).is_none());
        }
    }
}

#[test]
fn generated_functions_do_not_invalidate_independent_callers() {
    for producer in [
        "fn id<T>(x:T)->T { x } fn make(x:i32)->i32 { id(x) }",
        "fn make(x:i32)->i32 { let f := fn(y:i32)->i32 => y+x; f(1) }",
    ] {
        let project = project();
        let path = project.modules[0].path.clone();
        let mut sources = BTreeMap::from([(path.clone(), String::new())]);
        let graph = PackageGraph::declared_with_overrides(project, sources.clone()).unwrap();
        let compilation = graph.compilation();
        let mut session = memobits_compiler::incremental::Session::default();
        for (i, n) in ["40", "41", "true", "42"].into_iter().enumerate() {
            sources.insert(
                path.clone(),
                format!(
                    "{producer} fn run(x:i32)->i32 {{ make(x) }} fn main()->i32 {{ run({n}) }}"
                ),
            );
            let request = || Request {
                compilation: &compilation,
                target: Target::Application,
                sources: &sources,
            };
            let cold = request().check();
            let warm = session.check(request());
            assert_eq!(warm.program(), cold.program.as_ref().map_err(Vec::as_slice));
            assert_eq!(warm.editor_diagnostics(), cold.editor_diagnostics());
            assert_eq!(
                warm.program().is_ok(),
                i != 2,
                "{producer} {:?}",
                cold.program.as_ref().err()
            );
            if i == 1 {
                assert!(session.reuse.body_edit, "{producer}");
                assert_eq!(session.reuse.checked_bodies, 1, "{producer}");
            }
        }
    }
}

#[test]
fn splitting_shared_interpolation_rebuilds_both_producers() {
    let project = project();
    let path = project.modules[0].path.clone();
    let mut sources = BTreeMap::from([(path.clone(), String::new())]);
    let graph = PackageGraph::declared_with_overrides(project, sources.clone()).unwrap();
    let compilation = graph.compilation();
    let mut session = memobits_compiler::incremental::Session::default();
    for (prefix, valid) in [
        ("abc", true),
        ("xyz", true),
        ("{missing}", false),
        ("abc", true),
    ] {
        sources.insert(
            path.clone(),
            format!(
                r#"
            fn first(x:i32)->string {{ "abc{{x}}" }}
            fn second(x:i32)->string {{ "{prefix}{{x}}" }}
            fn main()->i32 {{ if first(1).starts_with("abc") && second(1).starts_with("xyz") {{ 42 }} else {{ 0 }} }}
        "#
            ),
        );
        let request = || Request {
            compilation: &compilation,
            target: Target::Application,
            sources: &sources,
        };
        let cold = request().check();
        let warm = session.check(request());
        assert_eq!(warm.program(), cold.program.as_ref().map_err(Vec::as_slice));
        assert_eq!(warm.program().is_ok(), valid);
        assert_eq!(warm.editor_diagnostics(), cold.editor_diagnostics());
    }
}

#[test]
fn reexported_generic_producer_tracks_fanout_and_shifted_diagnostics() {
    let mut project = project();
    for name in ["math", "facade"] {
        project.modules.push(Module {
            name: name.into(),
            path: format!("virtual/src/{name}.mb").into(),
        });
    }
    let main = project.modules[0].path.clone();
    let math = project.modules[1].path.clone();
    let facade = project.modules[2].path.clone();
    let mut clients = String::new();
    for i in 0..32 {
        clients.push_str(&format!("fn client{i}()->i32 {{ call() }}\n"));
    }
    clients.push_str("fn main()->i32 { client0() }");
    let mut sources = BTreeMap::from([
        (main.clone(), clients.clone()),
        (math.clone(), String::new()),
        (facade, "pub use math::value as answer;".into()),
    ]);
    let graph = PackageGraph::declared_with_overrides(project, sources.clone()).unwrap();
    let compilation = graph.compilation();
    let mut session = memobits_compiler::incremental::Session::default();
    for (prefix, ty, literal) in [
        ("", "i32", "42"),
        ("", "bool", "true"),
        ("// π\n", "bool", "true"),
        ("// π\n", "i32", "42"),
        ("fn extra() {}\n", "i32", "42"),
        ("", "i32", "42"),
    ] {
        sources.insert(
            main.clone(),
            format!("use facade::answer as call;\n{prefix}{clients}"),
        );
        sources.insert(
            math.clone(),
            format!("fn id<T>(x:T)->T {{ x }} pub fn value()->{ty} {{ id({literal}) }}"),
        );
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
        assert_eq!(warm.resolution().warnings, fresh.resolution.warnings);
        assert_eq!(
            warm.program().is_ok(),
            ty == "i32",
            "{:?}",
            warm.editor_diagnostics()
        );
        if ty == "bool" {
            assert!(warm
                .editor_diagnostics()
                .iter()
                .any(|d| d.code.category() == Category::Type));
        }
    }
}

#[test]
fn breaking_a_recursive_call_cycle_drops_heap_facts_across_callers() {
    let project = project();
    let path = project.modules[0].path.clone();
    let mut sources = BTreeMap::from([(path.clone(), String::new())]);
    let graph = PackageGraph::declared_with_overrides(project, sources.clone()).unwrap();
    let compilation = graph.compilation();
    let mut session = memobits_compiler::incremental::Session::default();
    let cycle = r#"if stop { let s := "a".concat("b"); return s; } let s := first(true); s"#;
    for (body, heap) in [(cycle, true), (r#""ab""#, false), (cycle, true)] {
        sources.insert(
            path.clone(),
            format!(
                r#"
            fn main()->i32 {{ let s := outer(); s.len() as i32 }}
            fn outer()->string {{ let s := first(false); s }}
            fn first(stop:bool)->string {{ let s := second(stop); s }}
            fn second(stop:bool)->string {{ {body} }}
        "#
            ),
        );
        let request = || Request {
            compilation: &compilation,
            target: Target::Application,
            sources: &sources,
        };
        let cold = request().check().program.unwrap();
        let warm = session.check(request()).program().unwrap();
        assert_eq!(warm, &cold);
        let facts = warm.heap_strings();
        for name in ["main", "outer", "first"] {
            let slot = warm
                .functions
                .iter()
                .position(|f| f.path.name == name)
                .unwrap();
            assert_eq!(!facts[slot].locals.is_empty(), heap, "{name}");
        }
    }
}

#[test]
fn rebased_modules_refresh_ir_traps_and_diagnostics() {
    for body in ["let n := 2; 84 / n", "true"] {
        let mut session = memobits_compiler::incremental::Session::default();
        for (i, shifted) in [false, true, false].into_iter().enumerate() {
            let mut project = project();
            let path = project.modules[0].path.clone();
            let text = format!("// π\nfn main() -> i32 {{ {body} }}");
            let mut sources = BTreeMap::from([(path, text)]);
            if shifted {
                let path = std::path::PathBuf::from("virtual/src/extra.mb");
                sources.insert(path.clone(), "fn extra() {}".to_owned());
                project.modules.insert(
                    0,
                    Module {
                        name: "extra".into(),
                        path,
                    },
                );
            }
            let graph = PackageGraph::declared_with_overrides(project, sources.clone()).unwrap();
            let compilation = graph.compilation();
            let request = || Request {
                compilation: &compilation,
                target: Target::Application,
                sources: &sources,
            };
            let cold = request().check();
            let warm = session.check(request());
            assert!(warm.resolution() == &cold.resolution);
            let source = cold.resolution.modules["main"].id;
            assert_eq!(source.0, u32::from(shifted));
            assert_eq!(warm.program(), cold.program.as_ref().map_err(Vec::as_slice));
            assert_eq!(warm.editor_diagnostics(), cold.editor_diagnostics());
            assert_eq!(warm.program().is_err(), body == "true");
            assert!(!session.reuse.semantic);
            assert_eq!(session.reuse.rebased_modules, usize::from(i > 0));
            match cold.program {
                Ok(program) => {
                    let output = || Output::Application(FunctionId(0));
                    let options = memobits_wasm::CompileOptions::default();
                    let expected = emit(&program, output(), &options, false).unwrap();
                    let wasm = session
                        .compile(request(), output(), options, false)
                        .unwrap();
                    assert_eq!(wasm, &expected);
                    assert!(!wasm.trap_sites.is_empty());
                    assert!(wasm.trap_sites.iter().all(|span| span.source == source));
                    assert!(!session.reuse.artifact);
                }
                Err(errors) => assert!(errors
                    .iter()
                    .any(|e| e.span.is_some_and(|s| s.source == source))),
            }
        }
    }
}

#[test]
fn comment_edits_refresh_text_and_keep_artifacts_only_at_matching_offsets() {
    let project = project();
    let path = project.modules[0].path.clone();
    let graph = PackageGraph::declared_with_overrides(
        project,
        BTreeMap::from([(path.clone(), String::new())]),
    )
    .unwrap();
    let compilation = graph.compilation();
    let mut session = memobits_compiler::incremental::Session::default();
    for (prefix, suffix, hit) in [
        ("// π\n", "", false),
        ("// μ\n", "// longer trailing comment", true),
        ("// shifted\n", "", false),
    ] {
        let text = format!("{prefix}fn main() -> i32 {{ let n := 2; 84 / n }} {suffix}");
        let sources = BTreeMap::from([(path.clone(), text)]);
        let request = || Request {
            compilation: &compilation,
            target: Target::Application,
            sources: &sources,
        };
        let cold = request().check();
        let output = || Output::Application(FunctionId(0));
        let options = memobits_wasm::CompileOptions::default();
        let expected = emit(cold.program.as_ref().unwrap(), output(), &options, false).unwrap();
        assert_eq!(
            session
                .compile(request(), output(), options, false)
                .unwrap(),
            &expected
        );
        assert_eq!(session.reuse.semantic, hit);
        assert_eq!(session.reuse.artifact, hit);
        let warm = session.check(request());
        assert!(warm.resolution() == &cold.resolution);
        assert_eq!(warm.resolution().modules["main"].text, sources[&path]);
        assert_eq!(warm.program().unwrap(), cold.program.as_ref().unwrap());
        assert_eq!(warm.editor_diagnostics(), cold.editor_diagnostics());
    }
}

#[test]
fn batched_scalar_edits_preserve_module_slots_and_retry_invalid_bodies() {
    let mut project = project();
    let path = project.modules[0].path.clone();
    let helper = std::path::PathBuf::from("virtual/src/helper.mb");
    project.modules.push(Module {
        name: "helper".into(),
        path: helper.clone(),
    });
    let mut sources = BTreeMap::from([
        (path.clone(), String::new()),
        (helper.clone(), String::new()),
    ]);
    let graph = PackageGraph::declared_with_overrides(project, sources.clone()).unwrap();
    let compilation = graph.compilation();
    let mut session = memobits_compiler::incremental::Session::default();
    for (i, n) in [1, 2, 0, 3].into_iter().enumerate() {
        sources.insert(
            path.clone(),
            format!(
                "use helper::value; fn add()->i32 {{ {n} }} fn main()->i32 {{ value()+add() }}"
            ),
        );
        sources.insert(
            helper.clone(),
            format!("fn add()->i32 {{ 8/{n} }} pub fn value()->i32 {{ {n} }}"),
        );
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
        assert_eq!(warm.program().is_err(), n == 0);
        assert_eq!(session.reuse.local_edit, i == 1 || i == 3);
        assert_eq!(session.reuse.repaired, i == 3);
        if i == 1 {
            assert_eq!(session.reuse.checked_bodies, 1);
            assert_eq!(session.reuse.structural_functions, 1);
            assert_eq!(session.reuse.ownership_functions, 1);
        }
    }
}

#[test]
fn failed_ordinary_edit_reports_ownership_errors_and_withholds_evidence() {
    let project = project();
    let path = project.modules[0].path.clone();
    let graph = PackageGraph::declared_with_overrides(
        project,
        BTreeMap::from([(path.clone(), String::new())]),
    )
    .unwrap();
    let compilation = graph.compilation();
    let mut session = memobits_compiler::incremental::Session::default();
    for read in ["b", "a", "b"] {
        let text = format!(
            r#"fn stable()->i32 {{ 1 }} fn main()->i32 {{ let a := "x".concat("y"); let b := a; {read}.len() as i32 }}"#
        );
        let sources = BTreeMap::from([(path.clone(), text)]);
        let request = || Request {
            compilation: &compilation,
            target: Target::Application,
            sources: &sources,
        };
        let cold = request().check();
        let warm = session.check(request());
        assert_eq!(warm.program(), cold.program.as_ref().map_err(Vec::as_slice));
        assert_eq!(warm.editor_diagnostics(), cold.editor_diagnostics());
        assert_eq!(warm.program().is_err(), read == "a");
        if read == "a" {
            assert!(warm
                .editor_diagnostics()
                .iter()
                .any(|e| e.code.category() == Category::Borrow));
        }
        assert_eq!(session.reuse.structural_functions, 0);
        assert_eq!(session.reuse.ownership_functions, 0);
    }
}

#[test]
fn an_unchanged_item_cannot_certify_a_different_body_at_the_same_span() {
    let project = project();
    let path = project.modules[0].path.clone();
    let graph = PackageGraph::declared_with_overrides(
        project,
        BTreeMap::from([(path.clone(), String::new())]),
    )
    .unwrap();
    let compilation = graph.compilation();
    let resolve = |n| {
        let text =
            format!("fn a()->i32 {{ 40 }} type Row {{ n: i32 }} fn b()->i32 {{ a()+{n} }} fn main()->i32 {{ b() }}");
        let sources = BTreeMap::from([(path.clone(), text)]);
        let mut resolution = Request {
            compilation: &compilation,
            target: Target::Application,
            sources: &sources,
        }
        .resolve();
        // Model two generated declarations that share one source extent.
        let items = &mut resolution.modules.get_mut("main").unwrap().syntax.items;
        items[2].span = items[0].span;
        resolution
    };
    let previous = resolve(1);
    let current = resolve(2);
    let project = &compilation.project;
    let old = memobits_compiler::check(project, &previous).unwrap();
    let cold = memobits_compiler::check(project, &current).unwrap();
    assert_ne!(old, cold);
    let (warm, count) =
        memobits_analysis::relower_body_edits(project, &previous, &current, &old).unwrap();
    assert_eq!(warm, cold);
    assert_eq!(count, 2);
}

#[test]
fn first_use_type_registration_rechecks_only_producing_bodies() {
    let project = project();
    let path = project.modules[0].path.clone();
    let graph = PackageGraph::declared_with_overrides(
        project,
        BTreeMap::from([(path.clone(), String::new())]),
    )
    .unwrap();
    let compilation = graph.compilation();
    let mut session = memobits_compiler::incremental::Session::default();
    for n in [1, 2] {
        let text = format!(
            r#"
            fn first(input: borrow string) -> u32 {{
                match input.byte_at(0) {{ Some(x) => x as u32, None => 0, }}
            }}
            fn second(input: borrow string) -> u32 {{
                match input.byte_at(1) {{ Some(x) => x as u32, None => 0, }}
            }}
            fn lazy(input: borrow string) -> u32 defaults (input.find("x") ?? 0) {{}}
            fn stable() -> i32 {{ 40 }}
            fn main() -> i32 {{ stable() + {n} }}
        "#
        );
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
        let program = warm.program().unwrap();
        let origins = memobits_analysis::TypeOrigins::new(program);
        assert!(origins.contains(program.functions[0].span));
        assert!(!origins.contains(program.functions[1].span));
        assert!(origins.contains(program.functions[2].span));
        if n == 2 {
            assert!(session.reuse.body_edit);
            assert_eq!(session.reuse.checked_bodies, 2);
            assert_eq!(session.reuse.structural_functions, 4);
        }
    }
}

#[path = "snapshot/declarations.rs"]
mod declarations;
#[path = "snapshot/record_defaults.rs"]
mod record_defaults;

#[path = "snapshot/relocation.rs"]
mod relocation;
