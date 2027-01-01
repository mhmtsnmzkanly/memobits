//! Compare source diagnostics, typed bodies and emitted artifacts to an
//! independent uncached compilation after every successful or failed edit.
use super::*;
use memobits_compiler::incremental::{Reuse, Session};

fn compare(steps: &[(&str, bool)]) -> Vec<(Reuse, usize)> {
    compare_modules(steps, &[])
}

fn compare_modules(steps: &[(&str, bool)], fixed: &[(&str, &str)]) -> Vec<(Reuse, usize)> {
    compare_edit(
        if fixed.is_empty() { "main" } else { "model" },
        steps,
        fixed,
    )
}

fn compare_edit(
    module: &str,
    steps: &[(&str, bool)],
    fixed: &[(&str, &str)],
) -> Vec<(Reuse, usize)> {
    let mut project = project();
    let mut sources = BTreeMap::new();
    for (name, source) in fixed.iter().copied().chain([(module, "")]) {
        let path = std::path::PathBuf::from(format!("virtual/src/{}.mb", name.replace("::", "/")));
        if name != "main" {
            project.modules.push(Module {
                name: name.into(),
                path: path.clone(),
            });
        }
        sources.insert(path, source.to_owned());
    }
    let path = std::path::PathBuf::from(format!("virtual/src/{}.mb", module.replace("::", "/")));
    let graph = PackageGraph::declared_with_overrides(project, sources.clone()).unwrap();
    let compilation = graph.compilation();
    let mut session = Session::default();
    let mut stats = Vec::new();
    for &(source, valid) in steps {
        sources.insert(path.clone(), source.to_owned());
        let request = || Request {
            compilation: &compilation,
            target: Target::Application,
            sources: &sources,
        };
        let cold = request().check();
        let warm = session.check(request());
        assert!(warm.resolution() == &cold.resolution, "{source}");
        assert_eq!(
            warm.program(),
            cold.program.as_ref().map_err(Vec::as_slice),
            "{source}"
        );
        assert_eq!(
            warm.editor_diagnostics(),
            cold.editor_diagnostics(),
            "{source}"
        );
        assert_eq!(
            valid,
            warm.program().is_ok(),
            "{source}: {:?}",
            warm.editor_diagnostics()
        );
        stats.push((
            session.reuse,
            cold.program.as_ref().map_or(0, |p| p.functions.len()),
        ));
        if let Ok(program) = cold.program {
            let main = program
                .functions
                .iter()
                .position(|f| f.path.name == "main")
                .unwrap();
            let output = || Output::Application(FunctionId(main as u32));
            let options = memobits_wasm::CompileOptions::default();
            let expected = emit(&program, output(), &options, false).unwrap();
            assert_eq!(
                session
                    .compile(request(), output(), options, false)
                    .unwrap(),
                &expected
            );
        } else {
            assert!(!session.reuse.declaration_edit);
        }
    }
    stats
}

#[test]
fn isolated_signatures_and_records_retain_generated_bodies() {
    let initial = "fn id<T>(n:T)->T { n } fn main()->i32 { id(42) }
        fn convert(x:i32)->i32 { x } type Row { n:i32 }
        fn pass(r:Row)->Row { r } fn answer()->i32 { 42 }";
    let signature = initial.replace("x:i32)->i32", "x:u32)->u32");
    let field = signature.replace("n:i32", "n:u32");
    let multiple = initial.replace("answer()->i32", "answer()->u32");
    let stats = compare(&[
        (initial, true),
        (&signature, true),
        (&field, true),
        (&multiple, true),
    ]);
    for ((reuse, count), rebuilt) in stats[1..].iter().zip([1, 0, 2]) {
        assert!(*count > 4, "expected a specialization");
        assert!(reuse.declaration_edit, "{reuse:?}");
        assert_eq!(reuse.checked_bodies, count - rebuilt);
        assert!(!reuse.local_edit && !reuse.body_edit);
    }
    // The unchanged pass-through function still uses the changed type.
    assert!(stats[2].0.structural_functions < stats[2].1);
}

#[test]
fn referenced_signatures_and_projections_recheck_users_and_retain_callers() {
    for source in [
        "fn changed()->i32 { 42 } fn user()->i32 { changed() as i32 }
         fn main()->i32 { user() }",
        "fn changed(x:i32)->i32 { x as i32 } fn user()->i32 { changed(42) }
         fn main()->i32 { user() }",
        "type Row { n:i32 } fn read(r:Row)->i32 { r.n as i32 }
         fn user()->i32 { read(Row { n:42 }) } fn main()->i32 { user() }",
        "type Row { n:i32 } fn make()->Row { { n:42 } }
         fn user()->i32 { make().n as i32 } fn main()->i32 { user() }",
        r#"fn changed()->i32 { 0 }
           fn user()->i32 { ("x".byte_at(changed() as u32) ?? 0) as i32 }
           fn main()->i32 { user() }"#,
    ] {
        // Change both signedness and physical width at stable source offsets.
        for ty in ["u32", "i64"] {
            let edited = source.replacen("i32", ty, 1);
            let stats = compare(&[(source, true), (&edited, true), (source, true)]);
            for (reuse, count) in &stats[1..] {
                assert!(reuse.declaration_edit, "{edited}: {reuse:?}");
                assert_eq!(reuse.checked_bodies, count - 2, "{edited}");
            }
        }
    }
}

#[test]
fn nominal_aliases_propagate_but_reordered_fields_require_regular_checks() {
    let alias = "type Row { n:i32 } type Stored = Row;
        fn read(x:Stored)->i32 { x.n as i32 }
        fn user()->i32 { read(Row { n:42 }) } fn main()->i32 { user() }";
    let reordered = "type Row { x:i32, y:i32 }
        fn read(r:Row)->i32 { r.x - r.y }
        fn main()->i32 { read(Row { x:44, y:2 }) }";
    for (source, edited, expected) in [
        (alias, alias.replacen("i32", "u32", 1), true),
        (
            reordered,
            reordered.replace("x:i32, y:i32", "y:i32, x:i32"),
            false,
        ),
    ] {
        let stats = compare(&[(source, true), (&edited, true), (source, true)]);
        for (reuse, _) in &stats[1..] {
            assert_eq!(reuse.declaration_edit, expected, "{source}: {reuse:?}");
        }
    }
}

#[test]
fn changed_signatures_and_fields_cannot_hide_source_errors() {
    for source in [
        "fn changed()->i32 { 42 } fn main()->i32 { if false { changed() } else { 0 } }",
        // The caller's old IR has no instruction after the return. A
        // source-only dependency under a cast or tuple must still count.
        "fn changed(x:i32)->i32 { 1 } fn main()->i32 { return 1; changed(-1) as i32 }",
        "fn changed(x:i32)->i32 { 1 } fn main()->i32 { return 1; let v := (changed(-1), 0); 1 }",
        "type Row { n:i32 } fn main()->i32 { return 1; Row { n:-1 }.n as i32 }",
        "fn changed()->i32 { 42 } fn main()->i32 { let f := changed; f() }",
        "fn changed()->i32 { 42 } fn take(x:i32 = changed())->i32 { x } fn main()->i32 { take() }",
        "type Row { n:i32 } type Outer { row:Row }
         fn read(x:Outer)->i32 { x.row.n } fn main()->i32 { 42 }",
        "type Row { n:i32 } fn make()->Row { { n:42 } }
         fn main()->i32 { make().n }",
        "type Row { n:i32 } fn read(r:Row)->i32 { r.n } fn main()->i32 { 42 }",
        "type Row { n:i32 } extend { fn read(borrow self)->i32 { self.n } }
         fn main()->i32 { 42 }",
        "type Row { n:i32 = -1 } fn main()->i32 { 42 }",
        "fn changed()->i32 { 42 } type Row { n:i32 = changed() } fn main()->i32 { 42 }",
    ] {
        let edited = source.replacen("i32", "u32", 1);
        let stats = compare(&[(source, true), (&edited, false), (source, true)]);
        assert!(!stats[2].0.declaration_edit, "no evidence after failure");
    }
}

#[test]
fn locally_shadowed_function_does_not_create_a_global_dependency() {
    let source = "fn changed()->i32 { 42 } fn stable()->i32 { 41 }
        fn main()->i32 { let changed := stable; changed() }";
    let edited = source.replacen("i32", "u32", 1);
    let stats = compare(&[(source, true), (&edited, true)]);
    assert!(stats[1].0.declaration_edit);
    assert_eq!(stats[1].0.checked_bodies, stats[1].1 - 1);
}

#[test]
fn cast_and_tuple_dependencies_preserve_resolution_diagnostics_and_loading() {
    let project = project();
    let path = project.modules[0].path.clone();
    let source = "fn value()->i32 { 42 } fn main()->i32 {
        let pair := (value(), missing::item());
        let n := value() as i32;
        let ignored := unknown as i32;
        let value := n;
        value as i32
    }";
    let sources = BTreeMap::from([(path, source.to_owned())]);
    let graph = PackageGraph::declared_with_overrides(project, sources.clone()).unwrap();
    let compilation = graph.compilation();
    let request = Request {
        compilation: &compilation,
        target: Target::Application,
        sources: &sources,
    };
    let resolution = request.resolve();
    assert!(
        resolution.diagnostics.is_empty(),
        "{:?}",
        resolution.diagnostics
    );
    assert!(!resolution.modules.contains_key("missing"));
    let symbols = &resolution.symbols;
    let main = symbols.lookup_symbol("main", "main").unwrap();
    let value = symbols.lookup("main", "value").unwrap();
    let sites: Vec<_> = symbols
        .references()
        .iter()
        .filter(|site| site.owner == main.span && site.target == value)
        .map(|site| site.span.start)
        .collect();
    assert_eq!(
        sites,
        [
            source.find("value(),").unwrap(),
            source.find("value() as").unwrap()
        ]
    );
}

#[test]
fn earlier_parameter_cannot_hide_a_global_dependency_in_a_default() {
    // Parameter defaults are type-checked before function parameters enter
    // the checker scope. The resolver has already seen the first parameter.
    let source = "fn changed()->i32 { 42 }
        fn take(changed:i32, x:i32 = changed())->i32 { x }
        fn main()->i32 { 42 }";
    let edited = source.replacen("i32", "u32", 1);
    let stats = compare(&[(source, true), (&edited, false), (source, true)]);
    assert!(!stats[2].0.declaration_edit);
}

#[test]
fn literal_defaults_allow_unrelated_signature_reuse() {
    let source = "fn changed()->i32 { 42 }
        fn take(changed:i32, x:i32 = 42)->i32 { x }
        fn main()->i32 { take(3) }";
    let edited = source.replacen("i32", "u32", 1);
    let stats = compare(&[(source, true), (&edited, true), (source, true)]);
    for (reuse, count) in &stats[1..] {
        assert!(reuse.declaration_edit);
        assert_eq!(reuse.checked_bodies, count - 1);
    }
}

#[test]
fn public_declarations_recheck_imports_reexports_and_inferred_projections() {
    for (model, facade, main) in [
        (
            "pub fn pick()->i32 { 42 }",
            "pub use model::pick as chosen;",
            "use facade::chosen as get; fn user()->i32 { get() as i32 } fn main()->i32 { user() }",
        ),
        (
            "pub type Row { pub n:i32 } pub fn make()->Row { { n:42 } }",
            "pub use model::make as build;",
            "use facade; fn user()->i32 { facade::build().n as i32 } fn main()->i32 { user() }",
        ),
    ] {
        let edited = model.replacen("i32", "u32", 1);
        let stats = compare_modules(
            &[(model, true), (&edited, true), (model, true)],
            &[("main", main), ("facade", facade)],
        );
        for (reuse, count) in &stats[1..] {
            assert!(reuse.declaration_edit, "{model}: {reuse:?}");
            assert_eq!(reuse.checked_bodies, count - 2);
        }
        let invalid = main.replace(" as i32", "");
        compare_modules(
            &[(model, true), (&edited, false), (model, true)],
            &[("main", &invalid), ("facade", facade)],
        );
    }
}

#[test]
fn omitted_defaults_rebind_in_the_caller_even_after_return() {
    let model = "pub fn pick()->i32 { 42 }";
    let edited = model.replace("i32", "u32");
    let library = "fn pick()->i32 { 7 } pub fn take(x:i32 = pick())->i32 { x }";
    let main = "use model::pick; use library::take;
        fn stable()->i32 { take(42) }
        fn main()->i32 { return stable(); take() }";
    compare_modules(
        &[(model, true), (&edited, false), (model, true)],
        &[("main", main), ("library", library)],
    );
}

#[test]
fn only_default_declarations_and_actual_expansions_need_extra_checks() {
    let source = "fn changed()->i32 { 42 }
        fn take(x:i32 = -1)->i32 { x }
        fn explicit()->i32 { take(42) }
        fn implicit()->i32 { take() }
        fn main()->i32 { explicit() + implicit() }";
    let edited = source.replacen("i32", "u32", 1);
    let stats = compare(&[(source, true), (&edited, true), (source, true)]);
    for (reuse, count) in &stats[1..] {
        assert!(reuse.declaration_edit, "{reuse:?}");
        assert_eq!(reuse.checked_bodies, count - 3);
    }
}

#[test]
fn nested_module_imports_can_shadow_an_unrelated_type_qualifier() {
    let record = "pub type Row { pub n:i32 }";
    let edited = record.replace("i32", "u32");
    for (name, main) in [
        ("model", "use nested::model; fn main()->i32 { return 1; let x:model::Row = { n:-1 }; 0 }"),
        ("shadow", "use nested::model as shadow; fn main()->i32 { return 1; let x := shadow::Row { n:-1 }; 0 }"),
    ] {
        compare_edit("nested::model", &[(record,true), (&edited,false), (record,true)], &[("main",main),(name,record)]);
    }
}

#[test]
fn local_type_alias_does_not_hide_a_module_call_inside_a_cast() {
    let model = "pub fn pick(x:i32)->i32 { 1 }";
    let edited = model.replacen("i32", "u32", 1);
    let main = "use model; type model = i32; fn main()->i32 { return 1; model::pick(-1) as i32 }";
    compare_modules(
        &[(model, true), (&edited, false), (model, true)],
        &[("main", main)],
    );
}

#[test]
fn builtin_looking_paths_can_be_user_function_values() {
    for (module, name) in [
        ("char", "from_u32"),
        ("List", "with_capacity"),
        ("Option", "number"),
    ] {
        let source = format!("pub fn {name}(x:i32)->i32 {{ 1 }}");
        let edited = source.replacen("i32", "u32", 1);
        let main = format!(
            "use {module}; fn main()->i32 {{ return 1; let f := {module}::{name}; f(-1) }}"
        );
        compare_edit(
            module,
            &[(&source, true), (&edited, false), (&source, true)],
            &[("main", &main)],
        );
    }
}

#[test]
fn symbol_import_can_also_name_a_nested_module_prefix() {
    let record = "pub type Row { pub n:i32 } pub fn anchor()->i32 { 1 }";
    let edited = record.replacen("i32", "u32", 1);
    let nested = "pub fn model()->i32 { 1 }";
    let main = "use nested::model::child::anchor; use nested::model as alias;
        fn main()->i32 { return 1; let pair := ({ let x:alias::child::Row = { n:-1 }; 0 }, 0); 1 }";
    compare_edit(
        "nested::model::child",
        &[(record, true), (&edited, false), (record, true)],
        &[("main", main), ("nested", nested)],
    );
}

#[test]
fn hundred_provider_edits_keep_unchanged_callers_and_recover_diagnostics() {
    let consumer = "use model; fn main()->i32 { model::answer() }";
    let revisions: Vec<_> = (0..=100)
        .map(|index| {
            let cycle = index / 10;
            let (body, valid) = match index % 10 {
                0 | 1 => ("pub fn answer()->i32 { VALUE }", true),
                2 => ("pub fn answer()->i32 { VALUE + 1 }", true),
                3 => ("pub fn answer()->u32 { 41 }", false),
                4 => ("pub fn answer()->i32 { 41 }", true),
                5 => ("fn answer()->i32 { 41 }", false),
                6 => ("pub fn answer(", false),
                7 => ("pub fn answer()->i32 { 42 }", true),
                8 => (
                    "pub fn answer()->i32 { let a := \"x\".concat(\"\"); let b := a; a.len(); 42 }",
                    false,
                ),
                _ => ("pub fn answer()->i32 { VALUE }", true),
            };
            let prefix = if index % 2 == 0 { "" } else { "// π 🌙\r\n" };
            (
                format!("{prefix}pub const VALUE: i32 = {cycle}; {body}"),
                valid,
            )
        })
        .collect();
    let steps: Vec<_> = revisions.iter().map(|(s, v)| (s.as_str(), *v)).collect();
    compare_modules(&steps, &[("main", consumer)]);
}
