#[path = "common/app.rs"]
mod app_support;
mod common;
use app_support::app_fixture;

#[test]
fn lazy_assignment_checks_one_place_and_preserves_owners() {
    let f = app_fixture("optional-assignment", "optional");
    assert_eq!(
        f.result(
            r#"
type Row { field: i32? }
fn index(log: share List<u32>) -> u32 { log.push(1); 0 }
fn fill(n: share i32?) { n ??= 42; }
fn main() -> i32 {
    var log: List<u32> = [];
    var rows: List<Row> = [Row { field: None }];
    rows[index(log.share())].field ??= 42;
    rows[index(log.share())].field ??= { return 0; };
    assert(log.len() == 2);
    var name: string? = None;
    name ??= "memobits";
    name ??= "unused";
    let Some(text) := name else { return 0; };
    assert(text.len() == 8);
    var value: i32? = None;
    fill(value.share());
    assert((value ?? 0) == 42);
    rows[0].field ?? 0
}
"#
        ),
        "Result: i32(42)"
    );
}

#[test]
fn optional_assignment_checks_mutability_and_inner_type() {
    let f = app_fixture("optional-assignment-errors", "optional");
    for (body, code, message) in [
        ("let n: i32? = None; n ??= 1;", "TE004", "immutable"),
        ("var n := 1; n ??= 1;", "TE007", "optional target"),
        ("var n: i32? = None; n ??= false;", "TE002", "i32"),
    ] {
        f.rejects(&format!("fn main() -> i32 {{ {body} 0 }}"), code, message);
    }
}

#[test]
fn nested_option_keeps_one_layer_and_indexed_target_is_reserved() {
    let f = app_fixture("optional-nested", "optional");
    assert_eq!(
        f.result("fn main() -> i32 { var n:i32??=None; n??=Some(42); (n ?? None) ?? 0 }"),
        "Result: i32(42)"
    );
    f.rejects(
        "fn main() -> i32 { var xs: List<i32?> = [None]; xs[0] ??= { xs.push(None); 42 }; xs[0] ?? 0 }",
        "BE005",
        "while it is shared",
    );
}
