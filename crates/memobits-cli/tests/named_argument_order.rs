//! Named calls evaluate supplied expressions in source order.

mod common;
#[path = "common/project.rs"]
mod project_support;

use project_support::project_fixture;

#[test]
fn named_calls_preserve_evaluation_order_and_defaults() {
    let project = project_fixture(
        "memobits-named-order",
        "[package]\nname='named-order'\n[host.cli]\nentry='main::main'\n",
        &[(
            "main",
            r#"
fn pair(a: i32, b: i32, c: i32 = 3) -> i32 { a * 100 + b * 10 + c }
fn read(a: borrow string, b: i32) -> i32 { a.len() as i32 + b }
fn main() -> i32 {
    var n := 0;
    let result := pair(b: { n += 1; n }, a: { n += 1; n });
    let text := "abc".concat("");
    let length := read(b: { n += 1; n }, a: text.borrow());
    if result == 213 && n == 3 && length == 6 { 42 } else { 0 }
}
"#,
        )],
    );
    let build = project.run(&["build", "--core", "--output", "order.wasm"]);
    assert!(build.status.success(), "{build:?}");
    for args in [&["run"][..], &["run", "order.wasm"][..]] {
        let run = project.run(args);
        assert!(run.status.success(), "{run:?}");
        assert_eq!(run.stdout, b"Result: i32(42)\n");
    }
}

#[test]
fn reordered_owned_arguments_cannot_move_the_same_value_twice() {
    let project = project_fixture(
        "memobits-named-moves",
        "[package]\nname='named-moves'\n[host.cli]\nentry='main::main'\n",
        &[(
            "main",
            r#"
fn consume(a: string, b: string) -> u32 { a.len() + b.len() }
fn main() -> u32 {
    let value := "owned".concat("");
    consume(b: value, a: value)
}
"#,
        )],
    );
    let checked = project.run(&["check"]);
    assert!(!checked.status.success(), "{checked:?}");
    assert!(
        String::from_utf8_lossy(&checked.stderr).contains("BE001"),
        "{checked:?}"
    );
}
