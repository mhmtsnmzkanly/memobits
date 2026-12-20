use super::{err, run_both, Fixture};

#[test]
fn bodyless_nominal_types_remain_distinct() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='bodyless-types'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/remaining/bodyless_nominal_types_remain_distinct/case_01.mb"),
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
fn structs_run_from_source_and_artifact() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='structs'\n[host.cli]\nentry='app::main'\n",
    );
    let out = run_both(
        &f,
        include_str!("../fixtures/cli/structs/field_reads_and_construction.mb"),
    );
    assert!(out.contains("Result: i32(12)"), "{out}");
    // Mixed widths: every field reads back, `.copy()` yields an owned value.
    let out = run_both(
        &f,
        include_str!("../fixtures/cli/structs/mixed_field_widths.mb"),
    );
    assert!(out.contains("5000000001"), "{out}");
    // Initialisers run in source order, not declaration order.
    let out = run_both(
        &f,
        include_str!("../fixtures/cli/structs/initializer_evaluation_order.mb"),
    );
    assert!(out.contains("Result: i32(231)"), "{out}");
    // Bool field as a condition; alias to a struct; a parenthesised literal.
    let out = run_both(
        &f,
        include_str!("../fixtures/cli/structs/alias_and_boolean_field.mb"),
    );
    assert!(out.contains("Result: i32(10)"), "{out}");
}

#[test]
fn struct_diagnostics_are_rendered_with_stable_codes() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='structs'\n[host.cli]\nentry='app::main'\n",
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
            format!("{head} fn main() -> i32 {{ {body} }}"),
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
    // Owned public nominal records have a package ABI and carry layout metadata.
    f.write(
        "project.toml",
        "[package]\nname='structs'\n[host.cli]\nentry='app::main'\n[exports]\nf='app::f'\n",
    );
    f.write(
        "src/app.mb",
        include_str!("../fixtures/cli/structs/exported_parameter_rejected.mb"),
    );
    let build = f.run(&["build", "--core", "--lib", "--output", "records.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let wasm = std::fs::read(f.0.join("records.wasm")).unwrap();
    let interface = memobits_package_abi::PackageInterface::from_wasm(&wasm).unwrap();
    assert_eq!(
        interface.format_version,
        memobits_package_abi::FORMAT_VERSION
    );
    assert_eq!(interface.types[0].name, "P");
}

#[test]
fn structs_cross_module_boundaries_by_visibility() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='structs'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/geom.mb",
        include_str!("../fixtures/cli/structs/cross_module_geometry.mb"),
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/structs/cross_module_visibility_main.mb"),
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
    assert!(f.run(&["build", "--core"]).status.success());
    let artifact = f.run(&["run", &f.app_path()]);
    assert_eq!(source.stdout, artifact.stdout);

    // A struct with a private field cannot be built from another module, and
    // its private field is not readable there either.
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/structs/private_field_access_rejected.mb"),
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
