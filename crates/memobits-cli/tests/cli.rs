use std::{
    fs,
    path::PathBuf,
    process::{Command, Output},
    sync::atomic::{AtomicU64, Ordering},
};

static NEXT: AtomicU64 = AtomicU64::new(0);

#[test]
fn astar_example_checks_optimal_cost_and_unreachable_in_source_and_wasm() {
    assert_example_runs_in_both_modes("apps/astar", b"Result: Ok(i32(12))\n");
}

#[test]
fn enf_lexer_example_checks_byte_fixtures_in_source_and_wasm() {
    assert_example_runs_in_both_modes("apps/enf-lexer", b"Result: Ok(i32(0))\n");
}

#[test]
fn utf8_validator_example_checks_byte_fixtures_in_source_and_wasm() {
    assert_example_runs_in_both_modes("apps/utf8-validator", b"Result: Ok(i32(0))\n");
}

#[test]
fn language_guide_checks_bytes_array_equivalence_in_source_and_wasm() {
    assert_example_runs_in_both_modes("guide", b"Result: Ok(i32(42))\n");
}

#[test]
fn char_and_u32_are_distinct_scalar_types() {
    let f = Fixture::new();
    f.write("char-mismatch.mb", "fn main() -> bool { 'A' == 65 }");
    let message = err(f.run(&["analyze", "char-mismatch.mb"]), "TE002");
    assert!(message.contains("expected char"), "{message}");
}

#[test]
fn postfix_optional_type_runs_in_source_and_wasm() {
    let f = Fixture::new();
    f.write(
        "project.toml",
        "[package]\nname='optional-sugar'\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("fixtures/cli/optional/postfix.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: i32(42)\n");
    let build = f.run(&["build", "--output", "optional-sugar.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "optional-sugar.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, source.stdout);
}

#[test]
fn bodyless_nominal_types_remain_distinct_and_unconstructable() {
    let f = Fixture::new();
    f.write(
        "project.toml",
        "[package]\nname='bodyless-types'\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("fixtures/cli/remaining/bodyless_nominal_types_remain_distinct_and_unconstructable/case_01.mb"),
    );
    let diagnostic = err(f.run(&["run"]), "TE002");
    assert!(
        diagnostic.contains("expected Token, found Empty"),
        "{diagnostic}"
    );

    f.write(
        "src/main.mb",
        "type Token; fn main() { let value := Token {}; }",
    );
    let diagnostic = err(f.run(&["run"]), "TE023");
    assert!(
        diagnostic.contains("bodyless nominal type 'Token' cannot be constructed"),
        "{diagnostic}"
    );

    f.write("src/main.mb", "type Token<T>; fn main() {}");
    let diagnostic = err(f.run(&["run"]), "TE002");
    assert!(
        diagnostic.contains("generic bodyless types are not supported"),
        "{diagnostic}"
    );
}

#[test]
fn postfix_optional_type_rejects_mismatched_and_uninferred_values() {
    let f = Fixture::new();
    f.write(
        "project.toml",
        "[package]\nname='optional-errors'\nentry='main::main'\n",
    );
    for (source, code, message) in [
        (
            "fn main() { let value: i32? = Some(true); }",
            "TE002",
            "expected i32, found bool",
        ),
        (
            "fn main() { let value := None; }",
            "TE002",
            "cannot determine None's outcome type; provide a 'T?' annotation",
        ),
    ] {
        f.write("src/main.mb", source);
        let diagnostic = err(f.run(&["run"]), code);
        assert!(diagnostic.contains(message), "{source}: {diagnostic}");
    }
}

#[test]
fn postfix_optional_some_evaluates_its_payload_once_in_source_and_wasm() {
    let f = Fixture::new();
    f.write(
        "project.toml",
        "[package]\nname='optional-once'\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("fixtures/cli/optional/payload_once.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: i32(42)\n");
    let build = f.run(&["build", "--output", "optional-once.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "optional-once.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, source.stdout);
}

#[test]
fn postfix_optional_reference_grouping_keeps_current_transport_gate() {
    let f = Fixture::new();
    f.write(
        "project.toml",
        "[package]\nname='optional-reference-forms'\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        "fn take_optional_borrow(value: borrow i32?) {} fn main() {}",
    );
    let result = f.run(&["run"]);
    assert!(result.status.success(), "{result:?}");

    f.write(
        "src/main.mb",
        "fn take_borrowed_option(value: (borrow i32)?) {} fn main() {}",
    );
    let diagnostic = err(f.run(&["run"]), "TE017");
    assert!(
        diagnostic.contains("reference type arguments require embedded-loan tracking"),
        "{diagnostic}"
    );
}

#[test]
fn option_some_value_roundtrips_through_match() {
    let f = Fixture::new();
    f.write(
        "project.toml",
        "[package]\nname='option-roundtrip'\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!(
            "fixtures/cli/remaining/option_some_value_roundtrips_through_match/case_01.mb"
        ),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: i32(40)\n");
}

#[test]
fn a_user_type_named_bytes_is_an_ordinary_type_and_arrays_move() {
    let f = Fixture::new();
    f.write(
        "project.toml",
        "[package]\nname='bytes'\nentry='main::main'\n",
    );
    f.write("src/model.mb", "pub type Bytes = u8;");
    let source = "use self::model::Bytes;
        fn consume(data: array<u8, 1>) -> u8 { data[0] }
        fn main() -> u8 {
            let value: Bytes = 42;
            let data: array<u8, 1> = [value];
            consume(data)
        }";
    f.write("src/main.mb", source);
    let output = f.run(&["run"]);
    assert!(output.status.success(), "{output:?}");
    assert_eq!(output.stdout, b"Result: u8(42)\n");

    f.write(
        "src/main.mb",
        &source.replace("consume(data)", "consume(data); data[0]"),
    );
    err(f.run(&["run"]), "BE001");
}

fn assert_example_runs_in_both_modes(project: &str, expected: &[u8]) {
    let manifest = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../examples")
        .join(project)
        .join("project.toml");
    let manifest = manifest.to_str().unwrap();
    // Build into an isolated directory so the standalone run uses only Wasm.
    let f = Fixture::new();
    let source = f.run(&["run", "--project", manifest]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, expected);

    let build = f.run(&["build", "--project", manifest, "--output", "example.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "example.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, source.stdout);
}

#[test]
fn compiler_error_root_executes_as_an_owned_value() {
    let f = Fixture::new();
    f.write(
        "project.toml",
        "[package]\nname='errors'\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        "fn make() -> Error { Error { code: 17 } }
        fn main() -> u32 { let error := make(); error.code }",
    );
    let output = f.run(&["run"]);
    assert!(output.status.success(), "{:?}", output);
    assert_eq!(output.stdout, b"Result: u32(17)\n");
}

#[test]
fn inferred_options_execute_payload_once_in_source_and_artifact() {
    let f = Fixture::new();
    f.write(
        "project.toml",
        "[package]\nname='outcomes'\nentry='main::main'\n",
    );
    f.write(
        "src/helper.mb",
        include_str!("fixtures/cli/optional/inferred/helper.mb"),
    );
    f.write(
        "src/main.mb",
        include_str!("fixtures/cli/optional/inferred/main.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{:?}", source);
    assert_eq!(source.stdout, b"Result: i32(11)\n");
    let build = f.run(&["build", "--output", "option.wasm"]);
    assert!(build.status.success(), "{:?}", build);
    let bytes = fs::read(f.0.join("option.wasm")).unwrap();
    assert!(wasm_exports(&bytes).contains(&"main".to_owned()));
    let bare = Fixture::new();
    fs::write(bare.0.join("option.wasm"), bytes).unwrap();
    let artifact = bare.run(&["run", "option.wasm"]);
    assert!(artifact.status.success(), "{:?}", artifact);
    assert_eq!(source.stdout, artifact.stdout);
}

#[test]
fn unresolved_none_preserves_previous_artifact() {
    let f = Fixture::new();
    f.write(
        "project.toml",
        "[package]\nname='outcomes'\nentry='main::main'\n",
    );
    f.write("src/main.mb", "fn main() { let value := None; }");
    f.write("option.wasm", "existing artifact");
    let message = err(f.run(&["build", "--output", "option.wasm"]), "TE002");
    assert!(message.contains("'T?' annotation"), "{message}");
    assert_eq!(
        fs::read(f.0.join("option.wasm")).unwrap(),
        b"existing artifact"
    );
}

#[test]
fn owned_outcomes_execute_once_through_imported_aliases_in_source_and_artifact() {
    let f = Fixture::new();
    f.write(
        "project.toml",
        "[package]\nname='outcomes'\nentry='main::main'\n",
    );
    f.write(
        "src/model.mb",
        include_str!("fixtures/cli/outcomes/aliases/model.mb"),
    );
    f.write(
        "src/main.mb",
        include_str!("fixtures/cli/outcomes/aliases/main.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: i32(30)\n");

    let build = f.run(&["build", "--output", "outcomes.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let bytes = fs::read(f.0.join("outcomes.wasm")).unwrap();
    assert!(wasm_exports(&bytes).contains(&"main".to_owned()));
    let bare = Fixture::new();
    fs::write(bare.0.join("outcomes.wasm"), bytes).unwrap();
    let artifact = bare.run(&["run", "outcomes.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(source.stdout, artifact.stdout);
}

#[test]
fn project_outcomes_reject_invalid_error_argument_and_missing_context() {
    let f = Fixture::new();
    f.write(
        "project.toml",
        "[package]\nname='outcomes'\nentry='main::main'\n",
    );
    for (source, diagnostic) in [
        ("fn main() { let value := Ok(7); }", "'T ! E' annotation"),
        (
            "fn main() { let value: i32 ?! u32 = Ok(Some(7)); }",
            "requires Error",
        ),
    ] {
        f.write("src/main.mb", source);
        let message = err(f.run(&["analyze-project"]), "TE002");
        assert!(message.contains(diagnostic), "{message}");
    }
}

#[test]
fn derived_errors_execute_across_modules_in_source_and_artifact() {
    let f = Fixture::new();
    f.write(
        "project.toml",
        "[package]\nname='errors'\nentry='main::main'\n",
    );
    f.write(
        "src/origin.mb",
        include_str!("fixtures/cli/outcomes/derived/origin.mb"),
    );
    f.write(
        "src/model.mb",
        include_str!("fixtures/cli/outcomes/derived/model.mb"),
    );
    f.write(
        "src/main.mb",
        include_str!("fixtures/cli/outcomes/derived/main.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: i32(332)\n");
    let build = f.run(&["build", "--output", "errors.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let bare = Fixture::new();
    fs::copy(f.0.join("errors.wasm"), bare.0.join("errors.wasm")).unwrap();
    let artifact = bare.run(&["run", "errors.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(source.stdout, artifact.stdout);
}

#[test]
fn inherited_private_fields_keep_their_declaring_module() {
    let f = Fixture::new();
    f.write(
        "project.toml",
        "[package]\nname='errors'\nentry='main::main'\n",
    );
    f.write(
        "src/origin.mb",
        include_str!("fixtures/cli/outcomes/private_fields/origin.mb"),
    );
    f.write(
        "src/model.mb",
        include_str!("fixtures/cli/outcomes/private_fields/model.mb"),
    );
    f.write(
        "src/main.mb",
        include_str!("fixtures/cli/outcomes/private_fields/main.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: u32(11)\n");

    for (body, expected) in [
        (
            "let value := Leaf { code: 2, secret: 3, line: 5 };",
            "cannot construct struct 'Leaf' outside module 'origin'",
        ),
        (
            "let value := origin::make(); let n := value.secret;",
            "field 'secret' of struct 'Leaf' is private to module 'origin'",
        ),
        (
            "var value := origin::make(); value.secret = 6;",
            "field 'secret' of struct 'Leaf' is private to module 'origin'",
        ),
        (
            "let Leaf { code, secret, line } := origin::make();",
            "cannot destructure struct 'Leaf' outside module 'origin'",
        ),
    ] {
        // The descendant's own module has no extra access to inherited private fields.
        f.write(
            "src/model.mb",
            &format!(
                "use origin::Base;
                 pub type Mid: Base {{}}
                 pub type Leaf: Mid {{ pub line: u32 }}
                 fn invalid() {{ {body} }}"
            ),
        );
        let message = err(f.run(&["analyze-project"]), "TE025");
        assert!(message.contains(expected), "{message}");
        assert!(message.contains("model.mb:"), "{message}");
    }
}

#[test]
fn project_error_derivation_checks_base_visibility_and_cross_module_cycles() {
    let f = Fixture::new();
    f.write(
        "project.toml",
        "[package]\nname='errors'\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        "use origin::Base;
         pub type Derived: Base {}
         fn main() {}",
    );
    f.write("src/origin.mb", "type Base: Error {}");
    let message = err(f.run(&["analyze-project"]), "ME007");
    assert!(message.contains("'origin::Base' is private"), "{message}");

    f.write("src/origin.mb", "pub type Base: main::Derived {}");
    let message = err(f.run(&["analyze-project"]), "TE026");
    assert!(message.contains("error derivation cycle"), "{message}");

    f.write(
        "src/main.mb",
        "type Base: Error {}
         pub type Derived: Base {}
         fn main() {}",
    );
    let message = err(f.run(&["analyze-project"]), "ME010");
    assert!(message.contains("exposes private type 'Base'"), "{message}");
}

#[test]
fn outcome_entries_report_every_variant_from_source_and_standalone_artifacts() {
    let f = Fixture::new();
    let bare = Fixture::new();
    f.write(
        "project.toml",
        "[package]\nname='outcomes'\nentry='main::main'\n[build]\nstack_size=65520\n",
    );
    for (source, expected) in [
        (
            "fn main() -> u64 ! Error { Ok(18446744073709551615) }",
            "Ok(u64(18446744073709551615))",
        ),
        ("fn main() -> i8 ! Error { Ok(-20) }", "Ok(i8(-20))"),
        (
            "fn main() -> i32 ! Error { Err(Error { code: 4294967295 }) }",
            "Err(Error, code=4294967295)",
        ),
        (
            "fn main() -> bool ?! Error { Ok(Some(true)) }",
            "Ok(Some(bool(true)))",
        ),
        (
            "fn main() -> f64 ?! Error { Ok(Some(2.5)) }",
            "Ok(Some(f64(2.5)))",
        ),
        (
            "fn main() -> u64?! Error { Ok(Some(18446744073709551615)) }",
            "Ok(Some(u64(18446744073709551615)))",
        ),
        ("fn main() -> i32 ?! Error { Ok(None) }", "Ok(None)"),
        ("fn main() -> i8 ?! Error { Ok(None) }", "Ok(None)"),
        (
            "type ParseError: Error {} fn main() -> i32 ?! ParseError { Err(ParseError { code: 5 }) }",
            "Err(outcomes::main::ParseError, code=5)",
        ),
        (
            "fn main() -> u8 ?! Error { Err(Error { code: 9 }) }",
            "Err(Error, code=9)",
        ),
    ] {
        f.write("src/main.mb", source);
        let output = f.run(&["run"]);
        assert!(output.status.success(), "{source}: {output:?}");
        assert_eq!(output.stdout, format!("Result: {expected}\n").as_bytes());
        let build = f.run(&["build", "--output", "entry.wasm"]);
        assert!(build.status.success(), "{source}: {build:?}");
        fs::copy(f.0.join("entry.wasm"), bare.0.join("entry.wasm")).unwrap();
        let artifact = bare.run(&["run", "entry.wasm", "--entry", "main"]);
        assert!(artifact.status.success(), "{source}: {artifact:?}");
        assert_eq!(output.stdout, artifact.stdout, "{source}");
    }
}

#[test]
fn whole_ancestor_share_stores_keep_the_leaf_identity_and_fields() {
    let f = Fixture::new();
    let bare = Fixture::new();
    f.write(
        "project.toml",
        "[package]\nname='outcomes'\nentry='main::main'\n",
    );
    f.write(
        "src/errors.mb",
        include_str!("fixtures/cli/outcomes/ancestor_store/errors.mb"),
    );
    f.write(
        "src/main.mb",
        include_str!("fixtures/cli/outcomes/ancestor_store/main.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(
        source.stdout,
        b"Result: Err(outcomes::errors::Leaf, code=17)\n"
    );
    let build = f.run(&["build", "--output", "entry.wasm"]);
    assert!(build.status.success(), "{build:?}");
    fs::copy(f.0.join("entry.wasm"), bare.0.join("entry.wasm")).unwrap();
    let artifact = bare.run(&["run", "entry.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(source.stdout, artifact.stdout);
}

#[test]
fn outcome_entry_traps_keep_runtime_diagnostics() {
    let f = Fixture::new();
    f.write(
        "project.toml",
        "[package]\nname='outcomes'\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("fixtures/cli/outcomes/entry_trap.mb"),
    );
    let source = err(f.run(&["run"]), "RE007");
    assert!(
        source.contains("division by zero") && source.contains("main.mb"),
        "{source}"
    );
    let build = f.run(&["build", "--output", "entry.wasm"]);
    assert!(build.status.success(), "{build:?}");
    assert_eq!(source, err(f.run(&["run", "entry.wasm"]), "RE007"));
}

#[test]
fn outcome_entry_stack_overflow_is_a_trap() {
    let f = Fixture::new();
    f.write(
        "project.toml",
        "[package]\nname='outcomes'\nentry='main::main'\n[build]\nstack_size=4096\n",
    );
    f.write(
        "src/main.mb",
        include_str!("fixtures/cli/outcomes/stack_overflow.mb"),
    );
    let source = err(f.run(&["run"]), "RE008");
    let build = f.run(&["build", "--output", "entry.wasm"]);
    assert!(build.status.success(), "{build:?}");
    assert_eq!(source, err(f.run(&["run", "entry.wasm"]), "RE008"));
}

#[test]
fn outcome_entries_gate_aggregate_successes_parameters_and_unrelated_enums() {
    let f = Fixture::new();
    f.write(
        "project.toml",
        "[package]\nname='outcomes'\nentry='main::main'\n[export]\nwork='main::work'\n",
    );
    for (source, expected) in [
        (
            "fn main() -> array<i32, 1> ! Error { Ok([7]) }",
            "primitive success payload",
        ),
        (
            "fn main(n: i32) -> i32 ?! Error { Ok(Some(n)) }",
            "must take no parameters",
        ),
        (
            "type Lookalike [ Ok(i32), Err(Error) ] fn main() -> Lookalike { Lookalike::Ok(7) }",
            "cannot return enums",
        ),
    ] {
        f.write("src/main.mb", source);
        let message = err(f.run(&["build"]), "LE900");
        assert!(message.contains(expected), "{source}: {message}");
    }
    f.write(
        "src/main.mb",
        include_str!("fixtures/cli/remaining/outcome_entries_gate_aggregate_successes_parameters_and_unrelated_enums/case_01.mb"),
    );
    let message = err(f.run(&["build", "--lib"]), "LE900");
    assert!(message.contains("cannot return enums"), "{message}");
}

struct Fixture(PathBuf);
impl Fixture {
    fn new() -> Self {
        let path = std::env::temp_dir().join(format!(
            "memobits-cli-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir(&path).unwrap();
        Self(path)
    }
    fn write(&self, name: &str, text: &str) {
        let path = self.0.join(name);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, text).unwrap();
    }
    fn run(&self, args: &[&str]) -> Output {
        Command::new(env!("CARGO_BIN_EXE_mb"))
            .current_dir(&self.0)
            .args(args)
            .output()
            .unwrap()
    }
}
impl Drop for Fixture {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}
fn err(output: Output, code: &str) -> String {
    assert_eq!(output.status.code(), Some(1));
    assert!(output.stdout.is_empty());
    let text = String::from_utf8(output.stderr).unwrap();
    assert!(text.contains(code), "{text}");
    text
}

fn wasm_exports(bytes: &[u8]) -> Vec<String> {
    wasmparser::Validator::new().validate_all(bytes).unwrap();
    let mut names = Vec::new();
    for payload in wasmparser::Parser::new(0).parse_all(bytes) {
        if let wasmparser::Payload::ExportSection(exports) = payload.unwrap() {
            for export in exports {
                names.push(export.unwrap().name.to_owned());
            }
        }
    }
    names
}

#[test]
fn inventory_is_sorted_and_does_not_compile_sources() {
    let f = Fixture::new();
    f.write("project.toml", "[package]\nname='demo'\nversion='1.2'\nentry='main::run'\n[export]\nZed='z::Zed'\nAlpha='a::Alpha'\n");
    f.write("src/z.mb", "not valid source syntax");
    f.write("src/a/b.mb", "");
    f.write("src/ignored.txt", "");
    let output = f.run(&["project"]);
    assert!(output.status.success(), "{:?}", output);
    assert!(output.stderr.is_empty());
    let text = String::from_utf8(output.stdout).unwrap();
    assert!(text.contains("Package: demo\nVersion: 1.2\nEntry: main::run\n"));
    assert!(text.contains("Exports (2):\n  Alpha -> a::Alpha\n  Zed -> z::Zed\n"));
    assert!(text.contains(&format!(
        "Modules (2):\n  a::b -> {}\n  z -> z.mb\n",
        PathBuf::from("a").join("b.mb").display()
    )));
    assert_eq!(text.as_bytes(), f.run(&["project"]).stdout);
}

#[test]
fn override_uses_manifest_parent_for_sources() {
    let f = Fixture::new();
    f.write(
        "nested/custom.toml",
        "[package]\nname='override'\nentry='main::run'\nsrc='code'\n",
    );
    f.write("nested/code/main.mb", "");
    let output = f.run(&["project", "--project", "nested/custom.toml"]);
    assert!(output.status.success());
    assert!(String::from_utf8(output.stdout)
        .unwrap()
        .contains("Modules (1):\n  main -> main.mb\n"));
    let path = f.0.join("nested/custom.toml");
    assert!(f
        .run(&["project", "--project", path.to_str().unwrap()])
        .status
        .success());
}

#[test]
fn typed_project_failures_have_stable_codes() {
    let f = Fixture::new();
    err(f.run(&["project"]), "PE001");
    f.write("project.toml", "this is not TOML");
    err(f.run(&["project"]), "PE002");
    f.write("project.toml", "[package]\nname=''\nentry='main::run'\n");
    err(f.run(&["project"]), "PE003");
    f.write(
        "project.toml",
        "[package]\nname='demo'\nentry='main::run'\n",
    );
    err(f.run(&["project"]), "PE001");
    f.write("src/not-valid.mb", "");
    err(f.run(&["project"]), "PE003");
}

#[test]
fn cli_host_profile_is_validated_before_import_free_execution() {
    let f = Fixture::new();
    f.write(
        "project.toml",
        "[package]\nname='host-profile'\nentry='main::main'\n\n[host]\nprofile = \"cli\"\n",
    );
    f.write("src/main.mb", "fn main() -> i32 { 42 }");
    let project = f.run(&["project"]);
    assert!(project.status.success(), "{project:?}");
    assert!(String::from_utf8_lossy(&project.stdout).contains("Host profile: cli (import-free)"));
    let output = f.run(&["run"]);
    assert!(output.status.success(), "{output:?}");
    assert_eq!(output.stdout, b"Result: i32(42)\n");

    for (manifest, code, expected) in [
        (
            "[package]\nname='missing-profile'\nentry='main::main'\n[host]\n",
            "PE003",
            "host.profile is required",
        ),
        (
            "[package]\nname='unknown-profile'\nentry='main::main'\n[host]\nprofile = \"browser\"\n",
            "PE003",
            "unknown host profile",
        ),
        (
            "[package]\nname='host-capability'\nentry='main::main'\n[host]\nprofile = \"cli\"\ncapability = \"clock\"\n",
            "PE002",
            "invalid project manifest",
        ),
        (
            "[package]\nname='host-import'\nentry='main::main'\n[host]\nprofile = \"cli\"\n[host.imports]\nclock = \"clock.now\"\n",
            "PE002",
            "invalid project manifest",
        ),
    ] {
        f.write("project.toml", manifest);
        let output = err(f.run(&["run"]), code);
        assert!(output.contains(expected), "{output}");
    }
}

#[test]
fn project_inventory_labels_configured_host_imports() {
    let f = Fixture::new();
    f.write("project.toml", "[package]\nname='host-profile'\nentry='main::main'\n[host]\nprofile='cli'\n[[host.imports]]\nmodule='memobits:console'\nname='write_i32'\nparams=['i32']\nresult='unit'\n");
    f.write("src/main.mb", "this is not valid Memobits source");
    let output = f.run(&["project"]);
    assert!(output.status.success(), "{output:?}");
    assert!(output.stderr.is_empty());
    let stdout = String::from_utf8(output.stdout).unwrap();
    assert!(
        stdout.lines().any(|line| line == "Host profile: cli"),
        "{stdout}"
    );
    assert!(
        stdout.contains("  import memobits:console.write_i32"),
        "{stdout}"
    );
}

#[cfg(feature = "wasmtime")]
#[test]
fn exec_matches_run_for_unused_externref_table() {
    let f = Fixture::new();
    // (module (table 1 externref) (func (export "main") (result i32) i32.const 42))
    let bytes: &[u8] = &[
        0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00, // magic and version
        0x01, 0x05, 0x01, 0x60, 0x00, 0x01, 0x7f, // () -> i32
        0x03, 0x02, 0x01, 0x00, // one function of that type
        0x04, 0x04, 0x01, 0x6f, 0x00, 0x01, // one externref table
        0x07, 0x08, 0x01, 0x04, b'm', b'a', b'i', b'n', 0x00, 0x00, // export
        0x0a, 0x06, 0x01, 0x04, 0x00, 0x41, 0x2a, 0x0b, // return 42
    ];
    fs::write(f.0.join("externref.wasm"), bytes).unwrap();
    let run = f.run(&["run", "externref.wasm"]);
    let exec = f.run(&["exec", "externref.wasm"]);
    for output in [&run, &exec] {
        assert!(output.status.success(), "{output:?}");
        assert_eq!(output.stdout, b"Result: i32(42)\n");
        assert!(output.stderr.is_empty(), "{output:?}");
    }
    assert_eq!(run.status.code(), exec.status.code());
}

#[cfg(feature = "wasmtime")]
#[test]
fn exec_matches_run_for_the_same_outcome_artifact() {
    let f = Fixture::new();
    f.write(
        "project.toml",
        "[package]\nname='exec-parity'\nentry='main::main'\n",
    );
    f.write("src/main.mb", "fn main() -> i32 ! Error { Ok(42) }");
    assert!(f.run(&["build", "--output", "app.wasm"]).status.success());
    let run = f.run(&["run", "app.wasm"]);
    let exec = f.run(&["exec", "app.wasm"]);
    assert!(exec.status.success(), "{exec:?}");
    assert_eq!(exec.stdout, b"Result: Ok(i32(42))\n");
    assert_eq!(exec.stdout, run.stdout);
    assert_eq!(exec.stderr, run.stderr);
    assert_eq!(exec.status.code(), run.status.code());
}

#[cfg(feature = "wasmtime")]
#[test]
fn exec_parity_for_outcomes_traps_and_fuel() {
    let f = Fixture::new();
    f.write(
        "project.toml",
        "[package]\nname='exec-cases'\nentry='main::main'\n",
    );
    for (source, expected) in [
        ("fn main() -> i32 { 42 }", "Result: i32(42)\n"),
        ("fn main() {}", "Result: Unit\n"),
        (
            "fn main() -> i32 ?! Error { Ok(Some(42)) }",
            "Result: Ok(Some(i32(42)))\n",
        ),
        (
            "fn main() -> i32 ?! Error { Ok(None) }",
            "Result: Ok(None)\n",
        ),
        (
            "fn main() -> i32 ! Error { Err(Error { code: 9 }) }",
            "Result: Err(Error, code=9)\n",
        ),
    ] {
        f.write("src/main.mb", source);
        assert!(
            f.run(&["build", "--output", "app.wasm"]).status.success(),
            "{source}"
        );
        let run = f.run(&["run", "app.wasm"]);
        let exec = f.run(&["exec", "app.wasm"]);
        assert!(run.status.success(), "{run:?}");
        assert_eq!(exec.status.code(), run.status.code(), "{source}");
        assert_eq!(exec.stdout, run.stdout, "{source}");
        assert_eq!(exec.stderr, run.stderr, "{source}");
        assert_eq!(
            String::from_utf8(exec.stdout).unwrap(),
            expected,
            "{source}"
        );
    }
    f.write("src/main.mb", "fn main() { assert(false); }");
    assert!(f.run(&["build", "--output", "trap.wasm"]).status.success());
    let run = f.run(&["run", "trap.wasm"]);
    let exec = f.run(&["exec", "trap.wasm"]);
    assert_eq!(exec.status.code(), run.status.code());
    assert_eq!(exec.stdout, run.stdout);
    assert_eq!(exec.stderr, run.stderr);
    assert!(String::from_utf8_lossy(&exec.stderr).contains("assertion failed"));
    f.write("src/main.mb", "fn main() { loop {} }");
    assert!(f.run(&["build", "--output", "loop.wasm"]).status.success());
    let run = f.run(&["run", "loop.wasm", "--fuel", "100"]);
    let exec = f.run(&["exec", "loop.wasm", "--fuel", "100"]);
    assert_eq!(exec.status.code(), run.status.code());
    assert_eq!(exec.stderr, run.stderr);
    assert!(String::from_utf8_lossy(&exec.stderr).contains("fuel exhausted"));
}

#[cfg(feature = "wasmtime")]
#[test]
fn exec_parity_for_export_selection_invalid_input_and_stack_overflow() {
    let f = Fixture::new();
    f.write(
        "project.toml",
        "[package]\nname='exec-stack'\nentry='main::main'\n[build]\nstack_size=65536\n",
    );
    f.write(
        "src/main.mb",
        include_str!("fixtures/cli/remaining/exec_parity_for_export_selection_invalid_input_and_stack_overflow/case_01.mb"),
    );
    let build = f.run(&["build", "--output", "stack.wasm"]);
    assert!(build.status.success(), "{build:?}");
    for args in [
        vec!["stack.wasm", "--entry", "main"],
        vec!["stack.wasm", "--entry", "missing"],
    ] {
        let mut run_args = vec!["run"];
        run_args.extend(args.iter().copied());
        let mut exec_args = vec!["exec"];
        exec_args.extend(args.iter().copied());
        let run = f.run(&run_args);
        let exec = f.run(&exec_args);
        assert_eq!(exec.status.code(), run.status.code());
        assert_eq!(exec.stdout, run.stdout);
        assert_eq!(exec.stderr, run.stderr);
    }
    f.write("invalid.wasm", "not wasm");
    for command in ["run", "exec"] {
        let output = f.run(&[command, "invalid.wasm"]);
        assert!(!output.status.success());
        assert!(String::from_utf8_lossy(&output.stderr).contains("invalid WebAssembly module"));
    }
}

#[cfg(feature = "wasmtime")]
#[test]
fn exec_parity_for_typed_host_import() {
    let f = Fixture::new();
    f.write("project.toml", "[package]\nname='exec-host'\nentry='main::main'\n[host]\nprofile='cli'\n[[host.imports]]\nmodule='memobits:console'\nname='write_i32'\nparams=['i32']\nresult='unit'\n");
    f.write(
        "src/main.mb",
        "extern fn write_i32(value: i32); fn main() -> i32 { write_i32(42); 7 }",
    );
    let build = f.run(&["build", "--output", "host.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let run = f.run(&["run", "host.wasm", "--project", "project.toml"]);
    let exec = f.run(&["exec", "host.wasm", "--project", "project.toml"]);
    assert!(exec.status.success(), "{exec:?}");
    assert_eq!(exec.stdout, b"Host i32: 42\nResult: i32(7)\n");
    assert_eq!(exec.stdout, run.stdout);
    assert_eq!(exec.stderr, run.stderr);
    let no_host = f.run(&["exec", "host.wasm"]);
    assert!(!no_host.status.success());
    assert!(String::from_utf8_lossy(&no_host.stderr).contains("memobits:console.write_i32"));
}

#[cfg(not(feature = "wasmtime"))]
#[test]
fn exec_is_not_advertised_when_wasmtime_is_disabled() {
    let f = Fixture::new();
    let help = f.run(&["--help"]);
    assert!(help.status.success());
    assert!(!String::from_utf8_lossy(&help.stdout).contains("mb exec"));
    let output = f.run(&["exec", "app.wasm"]);
    assert!(!output.status.success());
    assert!(String::from_utf8_lossy(&output.stderr).contains("built without the wasmtime feature"));
}

#[test]
fn help_usage_and_unsupported_commands_are_truthful() {
    let f = Fixture::new();
    for args in [&["--help"][..], &["-h"], &["project", "--help"]] {
        let output = f.run(args);
        assert!(output.status.success());
        assert!(output.stderr.is_empty());
        let text = String::from_utf8(output.stdout).unwrap();
        assert!(text.contains("Usage: mb project [--project PATH]"));
        assert!(text.contains("mb resolve [--project PATH] [--lib]"));
        assert!(text.contains("mb ownership-project [--project PATH] [--lib]"));
        assert!(text.contains("one typed source-declared Wasm import"));
        assert!(text.contains("memobits:console.write_i32(i32) -> unit"));
        assert!(!text.contains("source-declared imports remain unsupported"));
        assert!(text.contains("mb check [--project PATH] [--lib]"));
        assert!(!text.contains("not supported yet"));
    }
    for args in [
        &[][..],
        &["unknown"],
        &["project", "--project"],
        &["project", "--project", "--help"],
        &["project", "extra"],
        &["project", "--project", "a", "--project", "b"],
        &["--help", "extra"],
        &["project", "--lib"],
        &["resolve", "--project"],
        &["resolve", "--lib", "--lib"],
        &["resolve", "--project", "a", "--project", "b"],
        &["build", "--output"],
        &["build", "--output", "a", "--output", "b"],
        &["build", "--lib", "--lib"],
        &["run", "app.wasm", "--entry"],
        &["run", "app.wasm", "--entry", "a", "--entry", "b"],
        &["run", "app.wasm", "--unexpected"],
        &["run", "--project", "project.toml", "--entry", "main"],
    ] {
        err(f.run(args), "PE004");
    }
    err(f.run(&["check"]), "PE001");
}

#[test]
fn build_writes_valid_application_and_library_wasm_exports() {
    let f = Fixture::new();
    f.write(
        "project.toml",
        "[package]\nname='demo'\nentry='app::main'\n",
    );
    f.write("src/app.mb", "fn main() -> i32 { 42 }");
    let output = f.run(&["build", "--output", "app.wasm"]);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(wasm_exports(&fs::read(f.0.join("app.wasm")).unwrap()).contains(&"main".into()));
    let output = f.run(&["build"]);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(f.0.join("target/memobits/app.wasm").is_file());

    f.write(
        "library/project.toml",
        "[package]\nname='lib'\n[export]\nplus='math::add'\n",
    );
    f.write(
        "library/src/math.mb",
        "pub fn add(value: i32) -> i32 { value }",
    );
    let output = f.run(&[
        "build",
        "--lib",
        "--project",
        "library/project.toml",
        "--output",
        "library.wasm",
    ]);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let names = wasm_exports(&fs::read(f.0.join("library.wasm")).unwrap());
    assert!(names.contains(&"plus".into()), "{names:?}");
    assert!(!names.contains(&"main".into()), "{names:?}");
}

#[test]
fn failed_build_preserves_existing_artifact_and_rejects_type_exports() {
    let f = Fixture::new();
    f.write(
        "project.toml",
        "[package]\nname='demo'\nentry='app::main'\n",
    );
    f.write(
        "src/app.mb",
        "fn main() { let x := [1]; let y := x; let z := x; }",
    );
    f.write("previous.wasm", "previous artifact");
    let message = err(f.run(&["build", "--output", "previous.wasm"]), "BE001");
    assert!(message.contains("app.mb:1:"), "{message}");
    assert_eq!(
        fs::read(f.0.join("previous.wasm")).unwrap(),
        b"previous artifact"
    );

    f.write(
        "library/project.toml",
        "[package]\nname='lib'\n[export]\nNumber='math::Number'\n",
    );
    f.write("library/src/math.mb", "pub type Number = i32;");
    let message = err(
        f.run(&[
            "build",
            "--lib",
            "--project",
            "library/project.toml",
            "--output",
            "type.wasm",
        ]),
        "PE006",
    );
    assert!(
        message.contains("type export 'Number' is unsupported"),
        "{message}"
    );
    assert!(!f.0.join("type.wasm").exists());
}

#[test]
fn source_and_artifact_run_use_the_same_wasm_runtime() {
    let f = Fixture::new();
    f.write(
        "project.toml",
        "[package]\nname='demo'\nentry='app::main'\n",
    );
    f.write("src/app.mb", "fn main() -> i32 { 42 }");
    let source = f.run(&["run"]);
    assert!(
        source.status.success(),
        "{}",
        String::from_utf8_lossy(&source.stderr)
    );
    assert_eq!(
        String::from_utf8(source.stdout).unwrap(),
        "Result: i32(42)\n"
    );

    let build = f.run(&["build", "--output", "app.wasm"]);
    assert!(
        build.status.success(),
        "{}",
        String::from_utf8_lossy(&build.stderr)
    );
    let artifact = f.run(&["run", "app.wasm"]);
    assert!(
        artifact.status.success(),
        "{}",
        String::from_utf8_lossy(&artifact.stderr)
    );
    assert_eq!(
        String::from_utf8(artifact.stdout).unwrap(),
        "Result: i32(42)\n"
    );
    let bare = Fixture::new();
    fs::copy(f.0.join("app.wasm"), bare.0.join("app.wasm")).unwrap();
    let without_project = bare.run(&["run", "app.wasm"]);
    assert!(
        without_project.status.success(),
        "{}",
        String::from_utf8_lossy(&without_project.stderr)
    );
    assert_eq!(
        String::from_utf8(without_project.stdout).unwrap(),
        "Result: i32(42)\n"
    );

    f.write("src/app.mb", "fn main() {}");
    let unit_source = f.run(&["run"]);
    assert!(unit_source.status.success());
    assert_eq!(
        String::from_utf8(unit_source.stdout).unwrap(),
        "Result: Unit\n"
    );
    let unit_build = f.run(&["build", "--output", "unit.wasm"]);
    assert!(unit_build.status.success());
    let unit_artifact = f.run(&["run", "unit.wasm"]);
    assert!(unit_artifact.status.success());
    assert_eq!(
        String::from_utf8(unit_artifact.stdout).unwrap(),
        "Result: Unit\n"
    );
}

#[test]
fn run_reports_runtime_and_compile_failures_with_nonzero_status() {
    let f = Fixture::new();
    f.write(
        "project.toml",
        "[package]\nname='demo'\nentry='app::main'\n",
    );
    f.write(
        "src/app.mb",
        "fn main() -> i32 { let value := 2147483647; value + 1 }",
    );
    let output = f.run(&["run"]);
    assert_eq!(output.status.code(), Some(1));
    let message = String::from_utf8(output.stderr).unwrap();
    assert!(message.contains("RE007"), "{message}");
    assert!(
        message.contains("integer overflow in addition"),
        "{message}"
    );
    assert!(message.contains("app.mb:1:"), "{message}");

    f.write("bad.wasm", "not a wasm module");
    assert!(err(f.run(&["run", "bad.wasm"]), "RE001").contains("invalid WebAssembly"));
    let build = f.run(&["build", "--output", "app.wasm"]);
    assert!(
        build.status.success(),
        "{}",
        String::from_utf8_lossy(&build.stderr)
    );
    assert!(
        err(f.run(&["run", "app.wasm", "--entry", "missing"]), "RE004")
            .contains("missing function export")
    );

    f.write(
        "src/app.mb",
        "fn main() { let value := [1]; let moved := value; let again := value; }",
    );
    let message = err(f.run(&["run"]), "BE001");
    assert!(message.contains("app.mb:1:"), "{message}");

    f.write("src/app.mb", "fn main(value: i32) -> i32 { value }");
    assert!(err(f.run(&["run"]), "RE005").contains("takes 1 parameter"));
}

#[test]
fn ownership_project_checks_resolved_roots_and_imported_moves() {
    let f = Fixture::new();
    f.write(
        "project.toml",
        "[package]\nname='demo'\nentry='main::main'\n[export]\nconsume='api::consume'\n",
    );
    f.write("src/api.mb", "pub fn consume(value: array<i32, 1>) {}");
    f.write(
        "src/main.mb",
        "use api::consume; fn main() { let value := [1]; consume(value); consume(value); }",
    );
    let message = err(f.run(&["ownership-project"]), "BE001");
    assert!(message.contains("main.mb:1:"), "{message}");
    assert!(message.contains("value"));

    // Library mode follows exports and must not load the application's entry.
    f.write("src/main.mb", "not valid source syntax");
    let output = f.run(&["ownership-project", "--lib"]);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let text = String::from_utf8(output.stdout).unwrap();
    assert!(text.contains("library exports"));
    assert!(text.contains("supported moves, loans and aggregate access checked"));
    assert!(text.contains("complete language safety not established"));
}

#[test]
fn ownership_project_accepts_supported_imported_calls() {
    let f = Fixture::new();
    f.write(
        "project.toml",
        "[package]\nname='demo'\nentry='main::main'\n[export]\nadd='math::add'\n[prelude]\nother_add='math::add'\n",
    );
    f.write("src/math.mb", "pub fn add(a: i32, b: i32) -> i32 { a + b }");
    f.write(
        "src/main.mb",
        include_str!(
            "fixtures/cli/remaining/ownership_project_accepts_supported_imported_calls/case_01.mb"
        ),
    );
    let output = f.run(&["ownership-project"]);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    f.write(
        "src/main.mb",
        "use absent::consume; fn main() { consume(1); }",
    );
    assert!(err(f.run(&["ownership-project"]), "ME003").contains("unavailable"));
}

#[test]
fn resolve_uses_target_roots_and_ignores_unreachable_sources() {
    let f = Fixture::new();
    f.write(
        "nested/project.toml",
        "[package]\nname='demo'\nentry='main::main'\n[export]\nadd='math::add'\n",
    );
    f.write(
        "nested/src/main.mb",
        "use self::math::add; fn main() -> i32 { add(1, 2) }",
    );
    f.write(
        "nested/src/math.mb",
        "pub fn add(a: i32, b: i32) -> i32 { a + b }",
    );
    f.write("nested/src/unreachable.mb", "not valid source syntax");
    let app = f.run(&["resolve", "--project", "nested/project.toml"]);
    assert!(app.status.success(), "{:?}", app);
    assert!(app.stderr.is_empty());
    let text = String::from_utf8(app.stdout).unwrap();
    assert!(
        text.contains("Resolved application entry: 2 reachable module(s)"),
        "{text}"
    );
    assert!(text.contains("names checked; further semantics, types, and ownership not checked"));
    assert!(text.contains("  main -> main.mb\n  math -> math.mb\n"));
    assert!(!text.contains("unreachable"));
    let lib = f.run(&["resolve", "--lib", "--project", "nested/project.toml"]);
    assert!(lib.status.success(), "{:?}", lib);
    let text = String::from_utf8(lib.stdout).unwrap();
    assert!(text.contains("Resolved library exports: 1 reachable module(s)"));
    assert!(text.contains("  math -> math.mb\n"));
    assert!(!text.contains("  main ->"));
}

#[test]
fn resolve_renders_source_diagnostics_and_root_errors() {
    let f = Fixture::new();
    f.write(
        "project.toml",
        "[package]\nname='demo'\nentry='main::main'\n[export]\nadd='math::add'\n",
    );
    f.write("src/main.mb", "fn main() { unknown_name; }");
    f.write("src/math.mb", "fn add() {}");
    let message = err(f.run(&["resolve"]), "NE001");
    assert!(message.contains("main.mb:1:"), "{message}");
    assert!(message.contains("unknown_name"));
    let message = err(f.run(&["resolve", "--lib"]), "ME007");
    assert!(message.contains("private"));
    f.write("src/main.mb", "fn main() { let x = 1; }");
    let message = err(f.run(&["resolve"]), "SE002");
    assert!(message.contains("main.mb:1:"), "{message}");
    f.write(
        "project.toml",
        "[package]\nname='demo'\n[export]\nadd='math::add'\n",
    );
    err(f.run(&["resolve"]), "ME001");
}

#[test]
fn syntax_reports_source_diagnostics_without_claiming_semantic_validation() {
    let f = Fixture::new();
    f.write("valid.mb", "fn main() -> i32 { unknown_name }");
    let output = f.run(&["syntax", "valid.mb"]);
    assert!(output.status.success());
    assert!(String::from_utf8(output.stdout)
        .unwrap()
        .contains("semantics not checked"));
    f.write("broken.mb", "fn main() { let x = 1; }");
    let message = err(f.run(&["syntax", "broken.mb"]), "SE002");
    assert!(message.contains("broken.mb:1:"));
    assert!(message.contains("let x = 1"));
    err(f.run(&["syntax"]), "PE004");
    err(f.run(&["syntax", "missing.mb"]), "PE001");
    err(f.run(&["syntax", "valid.mb", "extra.mb"]), "PE004");
}

#[test]
fn standalone_analysis_checks_types_and_loop_control() {
    let f = Fixture::new();
    f.write("valid.mb", "fn main() -> i32 { let value := 2; value + 3 }");
    let output = f.run(&["analyze", "valid.mb"]);
    assert!(output.status.success());
    assert!(String::from_utf8_lossy(&output.stdout).contains("ownership not checked"));
    f.write("invalid.mb", "fn main() { break; let value: bool = 1; }");
    let output = f.run(&["analyze", "invalid.mb"]);
    let message = err(output, "TE020");
    assert!(message.contains("TE002"));
    assert!(message.contains("invalid.mb:1:"));
    f.write("syntax.mb", "fn main( {");
    let message = err(f.run(&["analyze", "syntax.mb"]), "SE002");
    assert!(!message.contains("TE"));
}

#[test]
fn standalone_ownership_checks_moves_and_renders_source_errors() {
    let f = Fixture::new();
    f.write(
        "moves.mb",
        "fn main() { let x := [1]; let y := x; let z := x; }",
    );
    let message = err(f.run(&["ownership", "moves.mb"]), "BE001");
    assert!(message.contains("moves.mb:1:"), "{message}");
    assert!(message.contains("x"));

    f.write("reads.mb", "fn main() { let x := 1; x + x; }");
    let output = f.run(&["ownership", "reads.mb"]);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(String::from_utf8_lossy(&output.stdout)
        .contains("supported moves, loans and aggregate access checked"));

    f.write(
        "reinit.mb",
        "fn g(a: i32, b: i32) {} fn main() { var x := 1; g(x, { x = 2; 0 }); x + 1; }",
    );
    let output = f.run(&["ownership", "reinit.mb"]);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );

    f.write("types.mb", "fn main() { let x: bool = 1; }");
    assert!(err(f.run(&["ownership", "types.mb"]), "TE002").contains("types.mb:1:"));
    f.write("syntax.mb", "fn main( {");
    assert!(err(f.run(&["ownership", "syntax.mb"]), "SE002").contains("syntax.mb:1:"));
    for access in ["borrow", "share"] {
        f.write("access.mb", &format!("fn main(x: {access} i32) {{}}"));
        let output = f.run(&["ownership", "access.mb"]);
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
    }
}

#[test]
fn project_analysis_checks_imported_call_types() {
    let f = Fixture::new();
    f.write(
        "project.toml",
        "[package]\nname='test'\nentry='main::main'\n[export]\nadd='math::add'\n",
    );
    f.write("src/math.mb", "pub fn add(x: i32) -> i32 { x + 1 }");
    f.write("src/main.mb", "use math::add; fn main() -> i32 { add(2) }");
    assert!(f.run(&["analyze-project"]).status.success());
    assert!(f.run(&["analyze-project", "--lib"]).status.success());
    f.write(
        "src/main.mb",
        "use math::add; fn main() -> i32 { add(false) }",
    );
    let message = err(f.run(&["analyze-project"]), "TE002");
    assert!(message.contains("main.mb:1:"));
    assert!(f.run(&["analyze-project", "--lib"]).status.success());
}

#[test]
fn u8_to_u32_cast_and_method_run_from_source_and_standalone_wasm() {
    let f = Fixture::new();
    f.write(
        "project.toml",
        "[package]\nname='u8-widening'\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("fixtures/cli/numeric/u8_cast.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: Ok(u32(510))\n");
    let build = f.run(&["build", "--output", "widen.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "widen.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, source.stdout);
}

#[test]
fn numeric_casts_reject_nonnumeric_types_and_to_u32_stays_u8_only() {
    let f = Fixture::new();
    f.write(
        "project.toml",
        "[package]\nname='u8-widening-errors'\nentry='main::main'\n",
    );
    for (source, code, message) in [
        (
            "fn main() -> u32 { let bytes: array<u8, 1> = [42]; let value: u32 = bytes[0]; value }",
            "TE002",
            "expected u32, found u8",
        ),
        (
            "fn main() -> u32 { true as u32 }",
            "TE007",
            "integer or floating-point source and target",
        ),
        (
            "fn main() -> u32 { let value: u16 = 255; value.to_u32() }",
            "TE007",
            "requires a u8 value",
        ),
        (
            "fn main() -> u32 { let bytes: array<u8, 1> = [42]; bytes[0].to_u32(1) }",
            "TE007",
            "takes no arguments",
        ),
    ] {
        f.write("src/main.mb", source);
        let diagnostic = err(f.run(&["build"]), code);
        assert!(diagnostic.contains(message), "{source}: {diagnostic}");
    }
}

#[test]
fn numeric_casts_participate_in_constant_checks() {
    let f = Fixture::new();
    f.write(
        "project.toml",
        "[package]\nname='u8-widening-constants'\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        "fn main() -> u32 { let byte: u8 = 255; byte as u32 + 1 }",
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: u32(256)\n");

    f.write(
        "src/main.mb",
        "fn main() -> i8 { let value: u32 = 255; value as i8 }",
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: i8(-1)\n");

    f.write("src/main.mb", "fn main() -> i8 { 255 as u8 as i8 + 1 }");
    let static_cast = f.run(&["run"]);
    assert!(static_cast.status.success(), "{static_cast:?}");
    assert_eq!(static_cast.stdout, b"Result: i8(0)\n");
    let static_build = f.run(&["build", "--output", "constant-cast.wasm"]);
    assert!(static_build.status.success(), "{static_build:?}");
    let static_artifact = f.run(&["run", "constant-cast.wasm"]);
    assert_eq!(static_artifact.stdout, b"Result: i32(0)\n");

    f.write(
        "src/main.mb",
        "fn increment(value: i8) -> i8 { value + 1 } fn main() -> i8 { increment(-1) }",
    );
    let dynamic_cast = f.run(&["run"]);
    assert!(dynamic_cast.status.success(), "{dynamic_cast:?}");
    assert_eq!(dynamic_cast.stdout, static_cast.stdout);
    let dynamic_build = f.run(&["build", "--output", "dynamic-cast.wasm"]);
    assert!(dynamic_build.status.success(), "{dynamic_build:?}");
    let dynamic_artifact = f.run(&["run", "dynamic-cast.wasm"]);
    assert_eq!(dynamic_artifact.stdout, b"Result: i32(0)\n");

    f.write("src/main.mb", "fn main() -> i8 { 127 as i8 + 1 }");
    let overflow = err(f.run(&["build"]), "LE001");
    assert!(
        overflow.contains("integer overflow in statically known expression"),
        "{overflow}"
    );

    f.write(
        "src/main.mb",
        "fn increment(value: i8) -> i8 { value + 1 } fn main() -> i8 { increment(127) }",
    );
    let dynamic_overflow = err(f.run(&["run"]), "RE007");
    assert!(
        dynamic_overflow.contains("integer overflow in addition"),
        "{dynamic_overflow}"
    );
}

#[test]
fn numeric_cast_matrix_and_rust_boundaries_match_source_and_wasm() {
    let f = Fixture::new();
    f.write(
        "project.toml",
        "[package]\nname='cast-matrix'\nentry='main::main'\n",
    );
    let types = [
        "i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64", "f32", "f64",
    ];
    let boundaries: [(&str, &[&str]); 10] = [
        ("i8", &["-128", "-1", "0", "127"]),
        ("i16", &["-32768", "-1", "0", "32767"]),
        ("i32", &["-2147483647", "-1", "0", "2147483647"]),
        (
            "i64",
            &["-9223372036854775807", "-1", "0", "9223372036854775807"],
        ),
        ("u8", &["0", "1", "255"]),
        ("u16", &["0", "1", "65535"]),
        ("u32", &["0", "1", "4294967295"]),
        ("u64", &["0", "1", "18446744073709551615"]),
        ("f32", &["-3.4e38", "-1.9", "0.9", "1.9", "3.4e38"]),
        ("f64", &["-1e300", "-1.9", "0.9", "1.9", "1e300"]),
    ];
    let format_float = |value: f64| {
        if value.is_infinite() {
            if value.is_sign_negative() {
                "(-1.0 / 0.0)".to_owned()
            } else {
                "(1.0 / 0.0)".to_owned()
            }
        } else {
            format!("{value:?}")
        }
    };
    let mut source = String::new();
    let mut calls = String::new();
    let mut call_index = 0;
    for (from, values) in boundaries {
        let source_is_float = from.starts_with('f');
        for (sample_index, literal) in values.iter().enumerate() {
            let integer = (!source_is_float).then(|| literal.parse::<i128>().unwrap());
            let mut float = source_is_float.then(|| literal.parse::<f64>().unwrap());
            if from == "f32" {
                float = float.map(|value| (value as f32) as f64);
            }
            let function = format!("check_{from}_{sample_index}");
            source.push_str(&format!("fn {function}(value: {from}) -> bool {{\n"));
            for to in types {
                let expected = match to {
                    "i8" => integer
                        .map(|v| format!("{}", v as i8))
                        .or_else(|| float.map(|v| format!("{}", v as i8)))
                        .unwrap(),
                    "i16" => integer
                        .map(|v| format!("{}", v as i16))
                        .or_else(|| float.map(|v| format!("{}", v as i16)))
                        .unwrap(),
                    "i32" => integer
                        .map(|v| format!("{}", v as i32))
                        .or_else(|| float.map(|v| format!("{}", v as i32)))
                        .unwrap(),
                    "i64" => integer
                        .map(|v| format!("{}", v as i64))
                        .or_else(|| float.map(|v| format!("{}", v as i64)))
                        .unwrap(),
                    "u8" => integer
                        .map(|v| format!("{}", v as u8))
                        .or_else(|| float.map(|v| format!("{}", v as u8)))
                        .unwrap(),
                    "u16" => integer
                        .map(|v| format!("{}", v as u16))
                        .or_else(|| float.map(|v| format!("{}", v as u16)))
                        .unwrap(),
                    "u32" => integer
                        .map(|v| format!("{}", v as u32))
                        .or_else(|| float.map(|v| format!("{}", v as u32)))
                        .unwrap(),
                    "u64" => integer
                        .map(|v| format!("{}", v as u64))
                        .or_else(|| float.map(|v| format!("{}", v as u64)))
                        .unwrap(),
                    "f32" => integer
                        .map(|v| format_float(v as f32 as f64))
                        .or_else(|| float.map(|v| format_float(v as f32 as f64)))
                        .unwrap(),
                    "f64" => integer
                        .map(|v| format_float(v as f64))
                        .or_else(|| float.map(format_float))
                        .unwrap(),
                    _ => unreachable!(),
                };
                source.push_str(&format!("    value as {to} == {expected} &&\n"));
            }
            source.push_str("    true\n}\n");
            calls.push_str(&format!(
                "    if !{function}({literal}) {{ return Err(Error {{ code: {} }}); }}\n",
                call_index + 1
            ));
            call_index += 1;
        }
    }
    source.push_str("fn main() -> bool ! Error {\n");
    source.push_str(&calls);
    for ty in types {
        let one = if ty.starts_with('f') { "1.0" } else { "1" };
        source.push_str(&format!("    let source_{ty}: {ty} = {one};\n"));
    }
    for from in types {
        for to in types {
            let expected = if to.starts_with('f') { "1.0" } else { "1" };
            source.push_str(&format!("    if source_{from} as {to} != {expected} {{ return Err(Error {{ code: 1 }}); }}\n"));
        }
    }
    source.push_str(
        r#"
    let left: i32 = 4;
    let right: u32 = 5;
    let mixed_add: u32 = left as u32 + right;
    let mixed_mul: u32 = left as u32 * right;
    let byte: i8 = 255 as i8;
    let all_bits: u32 = 4294967295;
    let signed: i32 = all_bits as i32;
    let unsigned: u64 = (-1 as i32) as u64;
    let fraction: i32 = (-1.9) as i32;
    let nan: u32 = (0.0 / 0.0) as u32;
    let saturated: u64 = 1e300 as u64;
    let rounded: u64 = 16777217 as f32 as u64;
    let narrowed: f32 = 16777217 as f32;
    let positive_infinity: u64 = (1.0 / 0.0) as u64;
    let negative_infinity: u64 = (-1.0 / 0.0) as u64;
    let high_saturated: i8 = 1e300 as i8;
    let low_saturated: i8 = (-1e300) as i8;
    let float_overflow: f32 = 1e300 as f32;
    Ok(byte == -1 && signed == -1 && unsigned == 18446744073709551615
        && mixed_add == 9 && mixed_mul == 20
        && fraction == -1 && nan == 0 && saturated == 18446744073709551615
        && rounded == 16777216 && narrowed == 16777216.0
        && positive_infinity == 18446744073709551615 && negative_infinity == 0
        && high_saturated == 127 && low_saturated == -128
        && float_overflow == (1.0 / 0.0))
}
"#,
    );
    f.write("src/main.mb", &source);
    let run = f.run(&["run"]);
    assert!(run.status.success(), "{run:?}");
    assert_eq!(run.stdout, b"Result: Ok(bool(true))\n");
    let build = f.run(&["build", "--output", "casts.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "casts.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, run.stdout);
}

#[test]
fn u32_wrapping_add_and_mul_match_source_and_standalone_wasm() {
    let f = Fixture::new();
    f.write(
        "project.toml",
        "[package]\nname='u32-wrapping'\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("fixtures/cli/numeric/wrapping_arithmetic.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: Ok(u32(0))\n");
    let build = f.run(&["build", "--output", "wrapping.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "wrapping.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, source.stdout);

    f.write("src/main.mb", "fn main() -> u32 { 4294967295 + 1 }");
    let static_overflow = err(f.run(&["build"]), "LE001");
    assert!(
        static_overflow.contains("integer overflow in statically known expression"),
        "{static_overflow}"
    );

    f.write(
        "src/main.mb",
        "fn add(left: u32, right: u32) -> u32 { left + right } fn main() -> u32 { add(4294967295, 1) }",
    );
    let dynamic_overflow = err(f.run(&["run"]), "RE007");
    assert!(
        dynamic_overflow.contains("integer overflow in addition"),
        "{dynamic_overflow}"
    );
}

#[test]
fn u32_wrapping_methods_reject_wrong_types_and_arity() {
    let f = Fixture::new();
    f.write(
        "project.toml",
        "[package]\nname='u32-wrapping-errors'\nentry='main::main'\n",
    );
    for (source, code) in [
        (
            "fn main() -> u32 { let value: f64 = 1.0; value.wrapping_add(1); 0 }",
            "TE007",
        ),
        (
            "fn main() -> u32 { let value: u32 = 1; value.wrapping_mul(1, 2) }",
            "TE010",
        ),
    ] {
        f.write("src/main.mb", source);
        let diagnostic = err(f.run(&["build"]), code);
        assert!(diagnostic.contains("wrapping"), "{diagnostic}");
    }
}

#[test]
fn u32_bitwise_and_shifts_match_source_and_standalone_wasm() {
    let f = Fixture::new();
    f.write(
        "project.toml",
        "[package]\nname='u32-bit-ops'\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("fixtures/cli/numeric/bitwise_shifts.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: Ok(u32(42))\n");
    let build = f.run(&["build", "--output", "bits.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "bits.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, source.stdout);

    for count in [32, 33] {
        f.write(
            "src/main.mb",
            &format!("fn main() -> u32 {{ 1 << {count} }}"),
        );
        let static_shift = err(f.run(&["build"]), "LE003");
        assert!(
            static_shift.contains("shift count must be less than 32"),
            "{static_shift}"
        );

        f.write(
            "src/main.mb",
            &format!("fn shift(value: u32, count: u32) -> u32 {{ value >> count }} fn main() -> u32 ! Error {{ Ok(shift(1, {count})) }}"),
        );
        let dynamic_shift = err(f.run(&["run"]), "RE007");
        assert!(
            dynamic_shift.contains("shift count must be less than the bit width"),
            "{dynamic_shift}"
        );
    }

    for (source, diagnostic_code, message) in [
        (
            "fn main() -> u32 { let value: f64 = 1.0; value.bit_and(1); 0 }",
            "TE007",
            "bit_and() requires an integer receiver",
        ),
        (
            "fn main() -> u32 { let value: u32 = 1; value.bit_xor(1, 2) }",
            "TE010",
            "bit_xor() expects 1 argument",
        ),
        (
            "fn main() -> u32 { let count: i32 = 1; let value: u32 = 1; value << count }",
            "TE002",
            "expected u32",
        ),
    ] {
        f.write("src/main.mb", source);
        let diagnostic = err(f.run(&["build"]), diagnostic_code);
        assert!(diagnostic.contains(message), "{source}: {diagnostic}");
    }
}

#[test]
fn published_numeric_analysis_example_remains_valid() {
    let f = Fixture::new();
    f.write(
        "numeric.mb",
        include_str!("../../../examples/analysis/numeric.mb"),
    );
    let output = f.run(&["analyze", "numeric.mb"]);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn library_build_excludes_same_module_entry_and_unrelated_bodies() {
    let f = Fixture::new();
    f.write(
        "project.toml",
        "[package]\nname='demo'\nentry='main::main'\n[export]\nanswer='main::answer'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("fixtures/cli/remaining/library_build_excludes_same_module_entry_and_unrelated_bodies/case_01.mb"),
    );
    let output = f.run(&["build", "--lib", "--output", "library.wasm"]);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let bytes = fs::read(f.0.join("library.wasm")).unwrap();
    wasmparser::validate(&bytes).unwrap();
    let count = wasmparser::Parser::new(0)
        .parse_all(&bytes)
        .find_map(|payload| match payload.unwrap() {
            wasmparser::Payload::FunctionSection(section) => Some(section.count()),
            _ => None,
        })
        .unwrap();
    assert_eq!(count, 2);
    assert_eq!(wasm_exports(&bytes), vec!["answer".to_string()]);
}

#[test]
fn primitive_reference_checks_and_execution_work_in_cli() {
    let f = Fixture::new();
    f.write(
        "access.mb",
        "fn update(x: share i32) { x += 1; } fn main() { var x := 1; update(x.share()); x + 1; }",
    );
    let output = f.run(&["ownership", "access.mb"]);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    f.write(
        "conflict.mb",
        "fn main() { var x := 1; let r := x.borrow(); x = 2; r + 1; }",
    );
    assert!(err(f.run(&["ownership", "conflict.mb"]), "BE005").contains("conflict.mb:1:"));
    f.write(
        "project.toml",
        r#"[package]
name = "references"
entry = "main::main"
"#,
    );
    f.write(
        "src/main.mb",
        "fn update(x: share i32) { x += 1; } fn main() { var x := 1; update(x.share()); }",
    );
    let output = f.run(&["ownership-project"]);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let output = f.run(&["build"]);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let source = f.run(&["run"]);
    assert!(
        source.status.success(),
        "{}",
        String::from_utf8_lossy(&source.stderr)
    );
    let artifact = f.run(&["run", "target/memobits/app.wasm"]);
    assert!(
        artifact.status.success(),
        "{}",
        String::from_utf8_lossy(&artifact.stderr)
    );
    assert_eq!(source.stdout, artifact.stdout);
}

#[test]
fn share_writes_are_visible_across_modules_in_source_and_artifact_runs() {
    let f = Fixture::new();
    f.write(
        "project.toml",
        r#"[package]
name = "reference-result"
entry = "main::main"
"#,
    );
    f.write(
        "src/math.mb",
        "pub fn update(value: share i32) { value += 2; }",
    );
    f.write(
        "src/main.mb",
        include_str!("fixtures/cli/ownership/cross_module_share_main.mb"),
    );
    let source = f.run(&["run"]);
    assert!(
        source.status.success(),
        "{}",
        String::from_utf8_lossy(&source.stderr)
    );
    assert!(String::from_utf8_lossy(&source.stdout).contains("42"));
    let built = f.run(&["build"]);
    assert!(
        built.status.success(),
        "{}",
        String::from_utf8_lossy(&built.stderr)
    );
    let artifact = f.run(&["run", "target/memobits/app.wasm"]);
    assert!(
        artifact.status.success(),
        "{}",
        String::from_utf8_lossy(&artifact.stderr)
    );
    assert_eq!(source.stdout, artifact.stdout);
}

#[test]
fn fixed_array_syntax_is_inspectable_and_read_only_arrays_are_executable() {
    let f = Fixture::new();
    f.write(
        "arrays.mb",
        "fn main() { let values: array<i32, 3> = [1, 2, 3]; values[0]; }",
    );
    let parsed = f.run(&["syntax", "arrays.mb"]);
    assert!(
        parsed.status.success(),
        "{}",
        String::from_utf8_lossy(&parsed.stderr)
    );
    let analyzed = f.run(&["analyze", "arrays.mb"]);
    assert!(
        analyzed.status.success(),
        "{}",
        String::from_utf8_lossy(&analyzed.stderr)
    );
    let owned = f.run(&["ownership", "arrays.mb"]);
    assert!(
        owned.status.success(),
        "{}",
        String::from_utf8_lossy(&owned.stderr)
    );
    // Repetition executes; repeating an owned binding is a repeated move.
    f.write("repeat.mb", "fn main() { let values := [1; 3]; }");
    let repeated = f.run(&["ownership", "repeat.mb"]);
    assert!(
        repeated.status.success(),
        "{}",
        String::from_utf8_lossy(&repeated.stderr)
    );
    f.write(
        "moved.mb",
        "fn main() { let x := [1, 2]; let values := [x; 3]; }",
    );
    assert!(err(f.run(&["ownership", "moved.mb"]), "BE001").contains("'x'"));
    f.write("nested.mb", "fn main() { let values := [[1; 2]; 3]; }");
    assert!(f.run(&["ownership", "nested.mb"]).status.success());
    // Reference-typed elements stay gated.
    f.write(
        "refs.mb",
        "fn main() { var x := 1; let values := [x.borrow()]; }",
    );
    err(f.run(&["ownership", "refs.mb"]), "TE017");
}

fn run_both(f: &Fixture, source: &str) -> String {
    f.write("src/app.mb", source);
    let direct = f.run(&["run"]);
    assert!(
        direct.status.success(),
        "{}",
        String::from_utf8_lossy(&direct.stderr)
    );
    let built = f.run(&["build"]);
    assert!(
        built.status.success(),
        "{}",
        String::from_utf8_lossy(&built.stderr)
    );
    let artifact = f.run(&["run", "target/memobits/app.wasm"]);
    assert!(
        artifact.status.success(),
        "{}",
        String::from_utf8_lossy(&artifact.stderr)
    );
    assert_eq!(direct.stdout, artifact.stdout);
    String::from_utf8_lossy(&direct.stdout).into_owned()
}

#[test]
fn array_mutation_repetition_and_moves_run_from_source_and_artifact() {
    let f = Fixture::new();
    f.write(
        "project.toml",
        "[package]\nname='arrays'\nentry='app::main'\n",
    );
    // The element expression runs once per slot, in order: elements are 1, 2, 3.
    let out = run_both(
        &f,
        include_str!("fixtures/cli/arrays/repetition_evaluation_order.mb"),
    );
    assert!(out.contains("123"), "{out}");
    let out = run_both(
        &f,
        include_str!("fixtures/cli/arrays/mutation_and_whole_array_move.mb"),
    );
    assert!(out.contains("59"), "{out}");
    // Element writes trap out of range from both runs.
    f.write(
        "src/app.mb",
        include_str!("fixtures/cli/arrays/dynamic_write_bounds_trap.mb"),
    );
    let source = f.run(&["run"]);
    assert_eq!(source.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&source.stderr).contains("RE007"));
    assert!(f.run(&["build"]).status.success());
    let artifact = f.run(&["run", "target/memobits/app.wasm"]);
    assert_eq!(artifact.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&artifact.stderr).contains("RE007"));
    // Compile-time rejections.
    f.write(
        "src/app.mb",
        "fn main() -> i32 { let a := [1]; a[0] = 2; 0 }",
    );
    err(f.run(&["run"]), "TE004");
    f.write(
        "src/app.mb",
        "fn main() -> i32 { let a := [1, 2]; let b := a; a[0] + b[0] }",
    );
    err(f.run(&["run"]), "BE001");
    f.write(
        "src/app.mb",
        "fn main() -> i32 { var a := [1]; a[1] = 2; 0 }",
    );
    err(f.run(&["run"]), "TE008");
    f.write(
        "src/app.mb",
        "fn main() -> i32 { let a: array<i64, 65537> = [0; 65537]; 0 }",
    );
    assert!(err(f.run(&["run"]), "LE900").contains("configured stack size"));
}

#[test]
fn array_programs_run_from_source_and_artifact_with_dynamic_bounds_traps() {
    let f = Fixture::new();
    f.write(
        "project.toml",
        "[package]\nname='arrays'\nentry='app::main'\n",
    );
    f.write(
        "src/app.mb",
        "fn main() -> i32 { let a := [1, 2, 3]; a[0] + a[2] }",
    );
    let source = f.run(&["run"]);
    assert!(
        source.status.success(),
        "{}",
        String::from_utf8_lossy(&source.stderr)
    );
    assert!(String::from_utf8_lossy(&source.stdout).contains('4'));
    let built = f.run(&["build"]);
    assert!(
        built.status.success(),
        "{}",
        String::from_utf8_lossy(&built.stderr)
    );
    let artifact = f.run(&["run", "target/memobits/app.wasm"]);
    assert!(
        artifact.status.success(),
        "{}",
        String::from_utf8_lossy(&artifact.stderr)
    );
    assert_eq!(source.stdout, artifact.stdout);

    // A dynamic out-of-range index traps from both source and artifact runs.
    f.write(
        "src/app.mb",
        include_str!("fixtures/cli/arrays/dynamic_read_bounds_trap.mb"),
    );
    let source = f.run(&["run"]);
    assert_eq!(source.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&source.stderr).contains("RE007"));
    let built = f.run(&["build"]);
    assert!(
        built.status.success(),
        "{}",
        String::from_utf8_lossy(&built.stderr)
    );
    let artifact = f.run(&["run", "target/memobits/app.wasm"]);
    assert_eq!(artifact.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&artifact.stderr).contains("RE007"));

    // Extracting an aggregate element into a binding is a compile-time error.
    f.write(
        "src/app.mb",
        "fn main() -> i32 { let a := [[1, 2], [3, 4]]; let x := a[1]; 0 }",
    );
    err(f.run(&["run"]), "TE022");
}

#[test]
fn fixed_array_types_are_checked_without_enabling_execution() {
    let f = Fixture::new();
    f.write(
        "arrays.mb",
        include_str!("fixtures/cli/arrays/fixed_types_and_nested_arrays.mb"),
    );
    let checked = f.run(&["analyze", "arrays.mb"]);
    assert!(
        checked.status.success(),
        "{}",
        String::from_utf8_lossy(&checked.stderr)
    );
    // Nested arrays are executable too.
    let owned = f.run(&["ownership", "arrays.mb"]);
    assert!(
        owned.status.success(),
        "{}",
        String::from_utf8_lossy(&owned.stderr)
    );
    f.write(
        "invalid.mb",
        "fn main() { let values: array<i32, 3> = [1, 2]; }",
    );
    let invalid = f.run(&["analyze", "invalid.mb"]);
    assert!(!invalid.status.success());
    assert!(String::from_utf8_lossy(&invalid.stderr).contains("invalid.mb:1:"));
}

#[test]
fn array_parameters_run_from_source_and_artifact() {
    let f = Fixture::new();
    f.write(
        "project.toml",
        "[package]\nname='arrays'\nentry='app::main'\n",
    );
    let sum = include_str!("fixtures/cli/arrays/borrow_parameter_sum_helper.mb");
    let fill = include_str!("fixtures/cli/arrays/share_parameter_fill_helper.mb");
    // A borrow parameter called twice on the same array.
    let out = run_both(
        &f,
        &format!(
            "{sum} fn main() -> i32 {{ let a := [1, 2, 3]; sum(a.borrow()) * 10 + sum(a.borrow()) }}"
        ),
    );
    assert!(out.contains("66"), "{out}");
    // The caller observes writes made through a share parameter.
    let out = run_both(
        &f,
        &format!("{fill} fn main() -> i32 {{ var a := [0; 4]; fill(a.share(), 10); a[0] + a[3] }}"),
    );
    assert!(out.contains("23"), "{out}");
    // An owned parameter moves the source and the callee sees the contents.
    let out = run_both(
        &f,
        include_str!("fixtures/cli/arrays/owned_parameter_move.mb"),
    );
    assert!(out.contains("44"), "{out}");
    // Recursion with an array borrow parameter.
    let out = run_both(
        &f,
        include_str!("fixtures/cli/arrays/recursive_borrow_parameter.mb"),
    );
    assert!(out.contains("118"), "{out}");

    // A dynamic out-of-range index inside the callee traps in both runs.
    f.write(
        "src/app.mb",
        include_str!("fixtures/cli/arrays/borrow_parameter_dynamic_bounds.mb"),
    );
    let source = f.run(&["run"]);
    assert_eq!(source.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&source.stderr).contains("RE007"));
    assert!(f.run(&["build"]).status.success());
    let artifact = f.run(&["run", "target/memobits/app.wasm"]);
    assert_eq!(artifact.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&artifact.stderr).contains("RE007"));

    // Compile-time diagnostics.
    f.write(
        "src/app.mb",
        include_str!("fixtures/cli/arrays/borrow_parameter_static_bounds.mb"),
    );
    err(f.run(&["run"]), "TE008");
    f.write(
        "src/app.mb",
        include_str!("fixtures/cli/arrays/borrow_parameter_length_mismatch.mb"),
    );
    err(f.run(&["run"]), "TE002");
    f.write(
        "src/app.mb",
        include_str!("fixtures/cli/arrays/owned_parameter_use_after_move.mb"),
    );
    err(f.run(&["run"]), "BE001");
    f.write(
        "src/app.mb",
        include_str!("fixtures/cli/arrays/borrow_parameter_write_rejected.mb"),
    );
    err(f.run(&["run"]), "TE004");
    f.write(
        "src/app.mb",
        include_str!("fixtures/cli/arrays/overlapping_share_parameters.mb"),
    );
    err(f.run(&["run"]), "BE005");
}

#[test]
fn array_results_if_values_and_nested_arrays_run_from_source_and_artifact() {
    let f = Fixture::new();
    f.write(
        "project.toml",
        "[package]\nname='arrays'\nentry='app::main'\n",
    );
    let sum = include_str!("fixtures/cli/arrays/borrow_parameter_sum_helper.mb");
    // A repetition-built result consumed by a borrow-taking sum and an owned call.
    let out = run_both(
        &f,
        &format!(
            "{sum} fn make(v: i32) -> array<i32, 3> {{ [v + 0; 3] }} fn own(a: array<i32, 3>) -> i32 {{ a[0] + a[2] }} fn main() -> i32 {{ let a := make(4); sum(a.borrow()) * 100 + own(make(5)) }}"
        ),
    );
    assert!(out.contains("1210"), "{out}");
    // An if-value chosen dynamically and recursion returning arrays.
    let out = run_both(
        &f,
        include_str!("fixtures/cli/arrays/conditional_and_recursive_results.mb"),
    );
    assert!(out.contains("2355"), "{out}");
    // A 3x3 matrix filled by nested loops, then traced and summed.
    let out = run_both(
        &f,
        include_str!("fixtures/cli/arrays/nested_matrix_trace_and_sum.mb"),
    );
    assert!(out.contains("1236"), "{out}");
    // Rows by borrow/share and a whole-row replacement.
    let out = run_both(
        &f,
        &format!(
            "{sum} fn zero(a: share array<i32, 3>) {{ a[0] = 0; a[1] = 0; a[2] = 0; }} fn main() -> i32 {{ var m := [[1, 2, 3], [4, 5, 6]]; zero(m[0].share()); m[1] = [7, 8, 9]; sum(m[0].borrow()) * 100 + sum(m[1].borrow()) }}"
        ),
    );
    assert!(out.contains("24"), "{out}");
    // Evaluation order of nested assignment: index, index, right-hand side.
    let out = run_both(
        &f,
        include_str!("fixtures/cli/arrays/nested_assignment_evaluation_order.mb"),
    );
    assert!(out.contains("123"), "{out}");

    // Either index of a nested read traps in both runs.
    for body in [
        "let m := [[1, 2], [3, 4]]; let i := 1; m[i + 1][0] + 0",
        "let m := [[1, 2], [3, 4]]; let i := 1; m[0][i + 1] + 0",
    ] {
        f.write("src/app.mb", &format!("fn main() -> i32 {{ {body} }}"));
        let source = f.run(&["run"]);
        assert_eq!(source.status.code(), Some(1));
        assert!(String::from_utf8_lossy(&source.stderr).contains("RE007"));
        assert!(f.run(&["build"]).status.success());
        let artifact = f.run(&["run", "target/memobits/app.wasm"]);
        assert_eq!(artifact.status.code(), Some(1));
        assert!(String::from_utf8_lossy(&artifact.stderr).contains("RE007"));
    }

    // Compile-time diagnostics.
    for (source, code) in [
        (
            "fn main() -> i32 { let m := [[1, 2], [3, 4]]; let r := m[0]; 0 }",
            "TE022",
        ),
        (
            "fn main() -> i32 { let m := [[1, 2], [3, 4]]; m[0][2] + 0 }",
            "TE008",
        ),
        (
            "fn main() -> i32 { let m := [[1, 2], [3, 4]]; m[2][0] + 0 }",
            "TE008",
        ),
        (
            include_str!("fixtures/cli/arrays/nested_write_with_live_borrow.mb"),
            "BE005",
        ),
        (
            include_str!("fixtures/cli/arrays/result_use_after_move.mb"),
            "BE001",
        ),
        (
            include_str!("fixtures/cli/arrays/result_temporary_index_rejected.mb"),
            "TE017",
        ),
        ("fn main() -> array<i32, 2> { [1, 2] }", "LE900"),
        (
            include_str!("fixtures/cli/arrays/nested_frame_size_limit.mb"),
            "LE900",
        ),
    ] {
        f.write("src/app.mb", source);
        err(f.run(&["run"]), code);
    }
}

#[test]
fn primitive_copy_runs_from_source_and_artifact_and_is_checked() {
    let f = Fixture::new();
    f.write(
        "project.toml",
        "[package]\nname='copies'\nentry='app::main'\n",
    );
    let out = run_both(
        &f,
        include_str!("fixtures/cli/ownership/explicit_primitive_copy_swap.mb"),
    );
    assert!(out.contains("321"), "{out}");
    let out = run_both(
        &f,
        include_str!("fixtures/cli/ownership/explicit_boolean_copy.mb"),
    );
    assert!(out.contains('7'), "{out}");
    // Compile-time rejections.
    for (source, code) in [
        (
            "fn main() -> i32 { let a := [1, 2]; let b := a.copy(); 0 }",
            "TE017",
        ),
        (
            "fn main() -> i32 { let a := [1, 2]; let b := a; a[0] + b[0] }",
            "BE001",
        ),
        (
            "fn main() -> i32 { let a := [[1, 2], [3, 4]]; let x := a[1]; 0 }",
            "TE022",
        ),
    ] {
        f.write("src/app.mb", source);
        err(f.run(&["run"]), code);
    }
}

#[test]
fn implicit_primitive_copies_run_from_source_and_artifact() {
    let f = Fixture::new();
    f.write(
        "project.toml",
        "[package]\nname='implicit'\nentry='app::main'\n",
    );
    let out = run_both(
        &f,
        include_str!("fixtures/cli/ownership/implicit_primitive_copy.mb"),
    );
    // 4 + 4 + 6 + 300 + 4 + 6 + 4
    assert!(out.contains("328"), "{out}");
    // Implicit copies are reads: a live share still conflicts.
    f.write(
        "src/app.mb",
        include_str!("fixtures/cli/ownership/implicit_copy_live_share.mb"),
    );
    err(f.run(&["run"]), "BE005");
}

#[test]
fn array_parameters_cross_modules_and_stay_out_of_exported_signatures() {
    let f = Fixture::new();
    f.write(
        "project.toml",
        "[package]\nname='arrays'\nentry='main::main'\n",
    );
    f.write(
        "src/vec.mb",
        include_str!("fixtures/cli/arrays/cross_module_vector_helpers.mb"),
    );
    f.write(
        "src/main.mb",
        include_str!("fixtures/cli/arrays/cross_module_parameter_main.mb"),
    );
    assert!(f.run(&["analyze-project"]).status.success());
    assert!(f.run(&["ownership-project"]).status.success());
    let source = f.run(&["run"]);
    assert!(
        source.status.success(),
        "{}",
        String::from_utf8_lossy(&source.stderr)
    );
    assert!(String::from_utf8_lossy(&source.stdout).contains("70"));
    assert!(f.run(&["build"]).status.success());
    let artifact = f.run(&["run", "target/memobits/app.wasm"]);
    assert_eq!(source.stdout, artifact.stdout);

    // Mismatched array types across a module boundary are type errors.
    f.write(
        "src/main.mb",
        include_str!("fixtures/cli/arrays/cross_module_length_mismatch.mb"),
    );
    err(f.run(&["run"]), "TE002");

    // Arrays and array references are rejected in exported signatures.
    f.write("src/main.mb", "fn main() -> i32 { 0 }\n");
    f.write(
        "project.toml",
        "[package]\nname='arrays'\nentry='main::main'\n[export]\ntotal='vec::total'\nfirst='vec::first'\n",
    );
    let message = err(f.run(&["build", "--lib"]), "LE900");
    assert!(message.contains("arrays or array references"), "{message}");
    f.write(
        "project.toml",
        "[package]\nname='arrays'\nentry='main::main'\n[export]\nfirst='vec::first'\n",
    );
    err(f.run(&["build", "--lib"]), "LE900");
    f.write("src/main.mb", "fn main(a: array<i32, 2>) -> i32 { 0 }\n");
    err(f.run(&["run"]), "LE900");
}

#[test]
fn structs_run_from_source_and_artifact() {
    let f = Fixture::new();
    f.write(
        "project.toml",
        "[package]\nname='structs'\nentry='app::main'\n",
    );
    let out = run_both(
        &f,
        include_str!("fixtures/cli/structs/field_reads_and_construction.mb"),
    );
    assert!(out.contains("Result: i32(12)"), "{out}");
    // Mixed widths: every field reads back, `.copy()` yields an owned value.
    let out = run_both(
        &f,
        include_str!("fixtures/cli/structs/mixed_field_widths.mb"),
    );
    assert!(out.contains("5000000001"), "{out}");
    // Initialisers run in source order, not declaration order.
    let out = run_both(
        &f,
        include_str!("fixtures/cli/structs/initializer_evaluation_order.mb"),
    );
    assert!(out.contains("Result: i32(231)"), "{out}");
    // Bool field as a condition; alias to a struct; a parenthesised literal.
    let out = run_both(
        &f,
        include_str!("fixtures/cli/structs/alias_and_boolean_field.mb"),
    );
    assert!(out.contains("Result: i32(10)"), "{out}");
}

#[test]
fn struct_diagnostics_are_rendered_with_stable_codes() {
    let f = Fixture::new();
    f.write(
        "project.toml",
        "[package]\nname='structs'\nentry='app::main'\n",
    );
    let head = "type P { x: i32, y: i32 } ";
    for (body, code, text) in [
        (
            "let p := P { x: 1 }; 0",
            "TE023",
            "missing field(s) in 'P' literal: y",
        ),
        (
            "let p := P { x: 1, y: 2, z: 3 }; 0",
            "TE023",
            "has no field 'z'",
        ),
        (
            "let p := P { x: 1, x: 2, y: 3 }; 0",
            "TE023",
            "more than once",
        ),
        (
            "let p := P { x: 1, y: true }; 0",
            "TE002",
            "expected i32, found bool",
        ),
        ("let p := Q { x: 1 }; 0", "NE003", "unknown type 'Q'"),
        ("let n := 1; n.x + 1", "TE024", "requires a struct value"),
        (
            "let p := P { x: 1, y: 2 }; p.z + 1",
            "TE024",
            "has no field 'z'",
        ),
        ("let p := P { x: 1, y: 2 }; p.x = 3; 0", "TE004", ""),
        (
            "if 1 == P { x: 1, y: 2 } { 1 } else { 2 }",
            "SE002",
            "wrap it in parentheses",
        ),
        (
            "let P { x, y: Q { z } } := P { x: 1, y: 2 }; 0",
            "SE002",
            "nested destructuring",
        ),
    ] {
        f.write(
            "src/app.mb",
            &format!("{head} fn main() -> i32 {{ {body} }}"),
        );
        let message = err(f.run(&["run"]), code);
        assert!(message.contains(text), "{body}: {message}");
        assert!(message.contains("app.mb:1:"), "{message}");
    }
    for (source, code, text) in [
        (
            "type A { a: A } fn main() -> i32 { 0 }",
            "TE026",
            "recursive struct",
        ),
        (
            "type A = B; type B = A; fn main() -> i32 { 0 }",
            "TE026",
            "alias cycle",
        ),
        (
            "type A { xs: array<A, 2> } fn main() -> i32 { 0 }",
            "TE026",
            "recursive struct",
        ),
        (
            "type E [ A, B ] fn main() -> i32 { let e: E = 1; 0 }",
            "TE002",
            "E",
        ),
    ] {
        f.write("src/app.mb", source);
        let message = err(f.run(&["run"]), code);
        assert!(message.contains(text), "{source}: {message}");
    }
    // Library exports with struct signatures are rejected too.
    f.write(
        "project.toml",
        "[package]\nname='structs'\nentry='app::main'\n[export]\nf='app::f'\n",
    );
    f.write(
        "src/app.mb",
        include_str!("fixtures/cli/structs/exported_parameter_rejected.mb"),
    );
    err(f.run(&["build", "--lib"]), "LE900");
}

#[test]
fn structs_cross_module_boundaries_by_visibility() {
    let f = Fixture::new();
    f.write(
        "project.toml",
        "[package]\nname='structs'\nentry='main::main'\n",
    );
    f.write(
        "src/geom.mb",
        include_str!("fixtures/cli/structs/cross_module_geometry.mb"),
    );
    f.write(
        "src/main.mb",
        include_str!("fixtures/cli/structs/cross_module_visibility_main.mb"),
    );
    assert!(f.run(&["analyze-project"]).status.success());
    assert!(f.run(&["ownership-project"]).status.success());
    let source = f.run(&["run"]);
    assert!(
        source.status.success(),
        "{}",
        String::from_utf8_lossy(&source.stderr)
    );
    assert!(String::from_utf8_lossy(&source.stdout).contains("Result: i32(66)"));
    assert!(f.run(&["build"]).status.success());
    let artifact = f.run(&["run", "target/memobits/app.wasm"]);
    assert_eq!(source.stdout, artifact.stdout);

    // A struct with a private field cannot be built from another module, and
    // its private field is not readable there either.
    f.write(
        "src/main.mb",
        include_str!("fixtures/cli/structs/private_field_access_rejected.mb"),
    );
    let message = err(f.run(&["run"]), "TE025");
    assert!(
        message.contains("cannot construct struct 'Account' outside module 'geom'"),
        "{message}"
    );
    assert!(
        message.contains("field 'balance' of struct 'Account' is private to module 'geom'"),
        "{message}"
    );

    // A private type cannot be named from another module, an unknown one is a name error.
    f.write("src/geom.mb", "type Hidden { x: i32 } pub fn f() {}\n");
    f.write(
        "src/main.mb",
        "fn main() -> i32 { let h := geom::Hidden { x: 1 }; 0 }\n",
    );
    err(f.run(&["run"]), "ME007");
    f.write(
        "src/main.mb",
        "fn main() -> i32 { let h := Nope { x: 1 }; 0 }\n",
    );
    err(f.run(&["run"]), "NE003");
}

fn stack_project(f: &Fixture, build: &str, source: &str) {
    f.write(
        "project.toml",
        &format!("[package]\nname='demo'\nentry='app::main'\n{build}"),
    );
    f.write("src/app.mb", source);
}

#[test]
fn build_stack_size_controls_frame_limits() {
    let f = Fixture::new();
    let big = include_str!("fixtures/cli/memory/large_stack_frame.mb");
    stack_project(&f, "", big);
    let text = err(f.run(&["run"]), "LE900");
    assert!(
        text.contains("1048576") && text.contains("[build].stack_size"),
        "{text}"
    );
    stack_project(&f, "[build]\nstack_size = 4194304\n", big);
    let out = f.run(&["build"]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let grid = include_str!("fixtures/cli/memory/nested_array_stack_frame.mb");
    stack_project(&f, "", grid);
    assert!(f.run(&["build"]).status.success());
}

#[test]
fn stack_exhaustion_is_a_distinct_runtime_error() {
    let f = Fixture::new();
    let source = include_str!("fixtures/cli/memory/recursive_stack_exhaustion.mb");
    stack_project(&f, "[build]\nstack_size = 65536\n", source);
    let text = err(f.run(&["run"]), "RE008");
    assert!(text.contains("stack overflow"), "{text}");
    // A subsequent run of shallower work is unaffected.
    stack_project(
        &f,
        "[build]\nstack_size = 65536\n",
        &source.replace("rec(100000)", "rec(3)"),
    );
    let out = f.run(&["run"]);
    assert!(
        String::from_utf8_lossy(&out.stdout).contains("Result: i32(6)"),
        "{out:?}"
    );
}

#[test]
fn invalid_build_settings_have_stable_codes() {
    let f = Fixture::new();
    for value in ["0", "-16", "100", "4100", "999999999999"] {
        stack_project(
            &f,
            &format!("[build]\nstack_size = {value}\n"),
            "pub fn main() {}",
        );
        err(f.run(&["project"]), "PE007");
    }
    stack_project(&f, "[build]\nstack_size = 'big'\n", "pub fn main() {}");
    err(f.run(&["project"]), "PE002");
    stack_project(&f, "[build]\nstack = 4096\n", "pub fn main() {}");
    err(f.run(&["project"]), "PE002");
}

#[test]
fn run_fuel_options_control_the_execution_budget() {
    let f = Fixture::new();
    f.write(
        "project.toml",
        "[package]\nname='demo'\nentry='app::main'\n",
    );
    f.write(
        "src/app.mb",
        include_str!("fixtures/cli/memory/execution_fuel_budget.mb"),
    );
    let default = f.run(&["run"]);
    assert!(default.status.success(), "{default:?}");
    assert_eq!(
        String::from_utf8(default.stdout).unwrap(),
        "Result: i32(100000)\n"
    );
    let build = f.run(&["build", "--output", "app.wasm"]);
    assert!(build.status.success(), "{build:?}");
    assert_eq!(
        String::from_utf8(f.run(&["run", "app.wasm"]).stdout).unwrap(),
        "Result: i32(100000)\n"
    );

    for args in [
        &["run", "--fuel", "1000"][..],
        &["run", "app.wasm", "--fuel", "1000"],
    ] {
        let text = err(f.run(args), "RE006");
        assert!(text.contains("--fuel"), "{text}");
    }
    for args in [
        &["run", "--fuel", "100000000"][..],
        &["run", "--no-fuel-limit"],
        &["run", "app.wasm", "--fuel", "100000000"],
        &["run", "app.wasm", "--no-fuel-limit"],
    ] {
        let out = f.run(args);
        assert_eq!(
            String::from_utf8(out.stdout).unwrap(),
            "Result: i32(100000)\n",
            "{args:?}: {}",
            String::from_utf8_lossy(&out.stderr)
        );
    }

    for args in [
        &["run", "--fuel"][..],
        &["run", "--fuel", "0"],
        &["run", "--fuel", "-5"],
        &["run", "--fuel", "1.5"],
        &["run", "--fuel", "abc"],
        &["run", "--fuel", "1", "--fuel", "2"],
        &["run", "--fuel", "1", "--no-fuel-limit"],
        &["run", "--no-fuel-limit", "--no-fuel-limit"],
        &["run", "app.wasm", "--fuel", "0"],
        &["run", "app.wasm", "--fuel"],
        &["run", "app.wasm", "--no-fuel-limit", "--fuel", "5"],
    ] {
        err(f.run(args), "PE004");
    }
}

#[test]
fn deep_recursion_with_frame_arrays_reports_stack_overflow_not_fuel() {
    let f = Fixture::new();
    f.write(
        "project.toml",
        "[package]\nname='demo'\nentry='app::main'\n",
    );
    f.write(
        "src/app.mb",
        include_str!("fixtures/cli/memory/deep_recursive_array_frames.mb"),
    );
    let text = err(f.run(&["run"]), "RE008");
    assert!(!text.contains("RE006"), "{text}");
    assert!(text.contains("stack overflow"), "{text}");
}

#[path = "cli_cases/components.rs"]
mod components;

#[path = "cli_cases/extensions.rs"]
mod extensions;

#[path = "cli_cases/generics.rs"]
mod generics;

#[path = "cli_cases/lists.rs"]
mod lists;

#[path = "cli_cases/operators.rs"]
mod operators;

#[path = "cli_cases/ownership.rs"]
mod ownership;

#[path = "cli_cases/strings.rs"]
mod strings;

#[path = "cli_cases/tuples.rs"]
mod tuples;
