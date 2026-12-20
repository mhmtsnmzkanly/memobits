use super::{err, wasm_exports, Fixture};
use std::fs;

#[test]
fn postfix_optional_type_runs_in_source_and_wasm() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='optional-sugar'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/optional/postfix.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: i32(42)\n");
    let build = f.run(&["build", "--core", "--output", "optional-sugar.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "optional-sugar.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, source.stdout);
}

#[test]
fn postfix_optional_type_rejects_mismatched_and_uninferred_values() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='optional-errors'\n[host.cli]\nentry='main::main'\n",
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
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='optional-once'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/optional/payload_once.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: i32(42)\n");
    let build = f.run(&["build", "--core", "--output", "optional-once.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "optional-once.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, source.stdout);
}

#[test]
fn postfix_optional_reference_grouping_keeps_current_transport_gate() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='optional-reference-forms'\n[host.cli]\nentry='main::main'\n",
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
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='option-roundtrip'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!(
            "../fixtures/cli/remaining/option_some_value_roundtrips_through_match/case_01.mb"
        ),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: i32(40)\n");
}

#[test]
fn inferred_options_execute_payload_once_in_source_and_artifact() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='outcomes'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/helper.mb",
        include_str!("../fixtures/cli/optional/inferred/helper.mb"),
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/optional/inferred/main.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{:?}", source);
    assert_eq!(source.stdout, b"Result: i32(11)\n");
    let build = f.run(&["build", "--core", "--output", "option.wasm"]);
    assert!(build.status.success(), "{:?}", build);
    let bytes = fs::read(f.0.join("option.wasm")).unwrap();
    assert!(wasm_exports(&bytes).contains(&"main".to_owned()));
    let bare = Fixture::new("memobits-cli");
    fs::write(bare.0.join("option.wasm"), bytes).unwrap();
    let artifact = bare.run(&["run", "option.wasm"]);
    assert!(artifact.status.success(), "{:?}", artifact);
    assert_eq!(source.stdout, artifact.stdout);
}

#[test]
fn unresolved_none_preserves_previous_artifact() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='outcomes'\n[host.cli]\nentry='main::main'\n",
    );
    f.write("src/main.mb", "fn main() { let value := None; }");
    f.write("option.wasm", "existing artifact");
    let message = err(
        f.run(&["build", "--core", "--output", "option.wasm"]),
        "TE002",
    );
    assert!(message.contains("'T?' annotation"), "{message}");
    assert_eq!(
        fs::read(f.0.join("option.wasm")).unwrap(),
        b"existing artifact"
    );
}
