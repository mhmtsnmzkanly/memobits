#[path = "common/app.rs"]
mod app_support;
mod common;

use app_support::app_fixture;

#[test]
fn grouped_bindings_evaluate_once_and_move_in_order() {
    let fixture = app_fixture("memobits-grouped", "grouped");
    assert_eq!(
        fixture.result(
            r#"
fn next(counter: share i32) -> i32 {
    counter += 1;
    counter.copy()
}
fn exit_early(counter: share i32) -> i32 {
    let owner := "early".concat(""), size := owner.len(), result := if size == 5 { return 42; } else { 0 }, skipped := next(counter.share());
    result + skipped
}
fn main() -> i32 {
    var n := 0;
    let a := next(n.share()), b := next(n.share()), a := a + b;
    var text := "a".concat("b"), moved := text, len: u32 = moved.len();
    text = "again";
    moved.push_str(text.borrow());
    len += moved.len();
    assert(n == 2);
    assert(a == 3);
    assert(b == 2);
    assert(exit_early(n.share()) == 42);
    assert(n == 2);
    assert(len == 9);
    42
}
"#
        ),
        "Result: i32(42)"
    );
}

#[test]
fn grouped_bindings_keep_ordinary_scope_type_and_move_errors() {
    let fixture = app_fixture("memobits-group-errors", "group_errors");
    for (body, code) in [
        ("let a := b, b := 1;", "NE001"),
        ("let a := 1, b: bool = a;", "TE002"),
        ("let a := 1, b := a; b = 3;", "TE004"),
        ("let a := \"hi\".concat(\"\"), b := a, c := a;", "BE001"),
    ] {
        fixture.rejects(&format!("fn main() {{ {body} }}"), code, "");
    }
}
