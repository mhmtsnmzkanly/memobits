use super::*;
use memobits_compiler::incremental::Session;

#[test]
fn record_default_edits_keep_declaration_scope_diagnostics_and_traps() {
    let mut project = project();
    let model = Module {
        name: "model".into(),
        path: "virtual/src/model.mb".into(),
    };
    let path = model.path.clone();
    project.modules.push(model);
    let caller = "use model::width as read_width;
        fn divisor()->bool { false }
        fn main()->i32 { read_width() }";
    let mut sources = BTreeMap::from([
        (project.modules[0].path.clone(), caller.to_owned()),
        (path.clone(), String::new()),
    ]);
    let graph = PackageGraph::declared_with_overrides(project, sources.clone()).unwrap();
    let compilation = graph.compilation();
    let mut session = Session::default();
    for expression in [
        "84 / divisor()",
        "42 / divisor()",
        "false",
        "126 / divisor()",
        "84 / divisor()",
    ] {
        let source = format!(
            "fn divisor()->i32 {{ 2 }}
            pub type Size {{ n:i32 }}
            pub fn width(s:Size = Size {{ n:{expression} }})->i32 {{ s.n }}"
        );
        sources.insert(path.clone(), source.clone());
        let request = || Request {
            compilation: &compilation,
            target: Target::Application,
            sources: &sources,
        };
        let fresh = request().check();
        let warm = session.check(request());
        assert!(warm.resolution() == &fresh.resolution);
        assert_eq!(
            warm.program(),
            fresh.program.as_ref().map_err(Vec::as_slice)
        );
        assert_eq!(warm.editor_diagnostics(), fresh.editor_diagnostics());
        assert_eq!(fresh.program.is_err(), expression == "false");
        if let Ok(program) = fresh.program {
            let main = program
                .functions
                .iter()
                .position(|f| f.path.name == "main")
                .unwrap();
            let output = || Output::Application(FunctionId(main as u32));
            let options = memobits_wasm::CompileOptions::default();
            let expected = emit(&program, output(), &options, false).unwrap();
            let actual = session
                .compile(request(), output(), options, false)
                .unwrap();
            assert_eq!(actual, &expected);
            assert!(actual
                .trap_sites
                .iter()
                .any(|site| source.get(site.start..site.end) == Some(expression)));
        } else {
            assert!(fresh
                .editor_diagnostics()
                .iter()
                .any(|d| d.code.to_string() == "TE002"));
        }
    }
}
