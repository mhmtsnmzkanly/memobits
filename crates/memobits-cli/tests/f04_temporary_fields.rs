//! Read scalar fields from temporary aggregate call results.
mod common;
use common::Fixture;

#[test]
fn scalar_fields_of_temporary_owners_run_in_source_and_wasm() {
    let f = Fixture::new("memobits-f04");
    f.write(
        "project.toml",
        "[package]\nname='f04'\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        r#"
type Point { x: u32, label: string }
fn make() -> Point { let label := "hello".concat("!"); Point { x: 42, label: label } }
fn tuple() -> (u32, bool) { (20, true) }
fn main() -> u32 { make().x + tuple().0 - 20 }
"#,
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: u32(42)\n");
    let build = f.run(&["build", "--output", "f04.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let wasm = f.run(&["run", "f04.wasm"]);
    assert!(wasm.status.success(), "{wasm:?}");
    assert_eq!(wasm.stdout, b"Result: i32(42)\n");
}

#[test]
fn temporary_fields_do_not_grant_owner_or_reference_access() {
    let f = Fixture::new("memobits-f04-negative");
    f.write(
        "project.toml",
        "[package]\nname='f04-negative'\nentry='main::main'\n",
    );
    for body in [
        "let text := make().label;",
        "let reference := make().x.borrow();",
        "make().x = 5;",
    ] {
        f.write(
            "src/main.mb",
            format!(
                r#"
type Point {{ x: u32, label: string }}
fn make() -> Point {{ Point {{ x: 42, label: "hello" }} }}
fn main() {{ {body} }}
"#
            ),
        );
        let output = f.run(&["check"]);
        assert!(!output.status.success(), "accepted {body}");
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(stderr.contains("TE0"), "{body}: {stderr}");
    }
}
