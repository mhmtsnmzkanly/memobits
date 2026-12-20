use super::{err, wasm_exports, Fixture};
use std::fs;

#[test]
fn compiler_error_root_executes_as_an_owned_value() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='errors'\n[host.cli]\nentry='main::main'\n",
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
fn owned_outcomes_execute_once_through_imported_aliases_in_source_and_artifact() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='outcomes'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/model.mb",
        include_str!("../fixtures/cli/outcomes/aliases/model.mb"),
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/outcomes/aliases/main.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: i32(30)\n");

    let build = f.run(&["build", "--core", "--output", "outcomes.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let bytes = fs::read(f.0.join("outcomes.wasm")).unwrap();
    assert!(wasm_exports(&bytes).contains(&"main".to_owned()));
    let bare = Fixture::new("memobits-cli");
    fs::write(bare.0.join("outcomes.wasm"), bytes).unwrap();
    let artifact = bare.run(&["run", "outcomes.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(source.stdout, artifact.stdout);
}

#[test]
fn project_outcomes_reject_invalid_error_argument_and_missing_context() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='outcomes'\n[host.cli]\nentry='main::main'\n",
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
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='errors'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/origin.mb",
        include_str!("../fixtures/cli/outcomes/derived/origin.mb"),
    );
    f.write(
        "src/model.mb",
        include_str!("../fixtures/cli/outcomes/derived/model.mb"),
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/outcomes/derived/main.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: i32(332)\n");
    let build = f.run(&["build", "--core", "--output", "errors.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let bare = Fixture::new("memobits-cli");
    fs::copy(f.0.join("errors.wasm"), bare.0.join("errors.wasm")).unwrap();
    let artifact = bare.run(&["run", "errors.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(source.stdout, artifact.stdout);
}

#[test]
fn inherited_private_fields_keep_their_declaring_module() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='errors'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/origin.mb",
        include_str!("../fixtures/cli/outcomes/private_fields/origin.mb"),
    );
    f.write(
        "src/model.mb",
        include_str!("../fixtures/cli/outcomes/private_fields/model.mb"),
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/outcomes/private_fields/main.mb"),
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
            format!(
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
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='errors'\n[host.cli]\nentry='main::main'\n",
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
    let f = Fixture::new("memobits-cli");
    let bare = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='outcomes'\n[host.cli]\nentry='main::main'\nstack_size=65520\n",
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
        let build = f.run(&["build", "--core", "--output", "entry.wasm"]);
        assert!(build.status.success(), "{source}: {build:?}");
        fs::copy(f.0.join("entry.wasm"), bare.0.join("entry.wasm")).unwrap();
        let artifact = bare.run(&["run", "entry.wasm", "--entry", "main"]);
        assert!(artifact.status.success(), "{source}: {artifact:?}");
        assert_eq!(output.stdout, artifact.stdout, "{source}");
    }
}

#[test]
fn whole_ancestor_share_stores_keep_the_leaf_identity_and_fields() {
    let f = Fixture::new("memobits-cli");
    let bare = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='outcomes'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/errors.mb",
        include_str!("../fixtures/cli/outcomes/ancestor_store/errors.mb"),
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/outcomes/ancestor_store/main.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(
        source.stdout,
        b"Result: Err(outcomes::errors::Leaf, code=17, stage=u8(3), line=u16(500))\n"
    );
    let build = f.run(&["build", "--core", "--output", "entry.wasm"]);
    assert!(build.status.success(), "{build:?}");
    fs::copy(f.0.join("entry.wasm"), bare.0.join("entry.wasm")).unwrap();
    let artifact = bare.run(&["run", "entry.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(source.stdout, artifact.stdout);
}

#[test]
fn outcome_entry_traps_keep_runtime_diagnostics() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='outcomes'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/outcomes/entry_trap.mb"),
    );
    let source = err(f.run(&["run"]), "RE007");
    assert!(
        source.contains("division by zero") && source.contains("main.mb"),
        "{source}"
    );
    let build = f.run(&["build", "--core", "--output", "entry.wasm"]);
    assert!(build.status.success(), "{build:?}");
    assert_eq!(source, err(f.run(&["run", "entry.wasm"]), "RE007"));
}

#[test]
fn outcome_entry_stack_overflow_is_a_trap() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='outcomes'\n[host.cli]\nentry='main::main'\nstack_size=4096\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/outcomes/stack_overflow.mb"),
    );
    let source = err(f.run(&["run"]), "RE008");
    let build = f.run(&["build", "--core", "--output", "entry.wasm"]);
    assert!(build.status.success(), "{build:?}");
    assert_eq!(source, err(f.run(&["run", "entry.wasm"]), "RE008"));
}

#[test]
fn outcome_entries_gate_aggregate_successes_parameters_and_unrelated_enums() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='outcomes'\n[host.cli]\nentry='main::main'\n[exports]\nwork='main::work'\n",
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
        let message = err(f.run(&["build", "--core"]), "LE900");
        assert!(message.contains(expected), "{source}: {message}");
    }
    f.write(
        "src/main.mb",
        include_str!(
            "../fixtures/cli/remaining/outcome_entries_gate_aggregate_successes_parameters_and_unrelated_enums/case_01.mb"
        ),
    );
    let package = f.run(&["build", "--core", "--lib", "--output", "lookalike.wasm"]);
    assert!(package.status.success(), "{package:?}");
    let bytes = fs::read(f.0.join("lookalike.wasm")).unwrap();
    let interface = memobits_package_abi::PackageInterface::from_wasm(&bytes).unwrap();
    assert!(interface
        .enums
        .iter()
        .any(|enumeration| enumeration.name == "Lookalike"));
}
