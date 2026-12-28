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
