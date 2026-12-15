//! Nonempty record literals select a nominal struct only from context.
#[path = "common/app.rs"]
mod app_support;
mod common;
use app_support::app_fixture;

#[test]
fn annotations_arguments_returns_and_nested_defaults_supply_context() {
    let f = app_fixture("memobits-record-context", "record-context");
    assert_eq!(
        f.result(
            r#"
type P { x: u8, y: u8 = 2 }
type Outer<T> { item: T, label: string = "label" }
type Alias = P;
fn make(x: u8) -> P { { x: x } }
fn total(p: P) -> i32 { (p.x + p.y) as i32 }
fn main() -> i32 {
    let p: Alias = { x: 40 };
    let o: Outer<P> = { item: { x: 40 } };
    assert(total(p) == 42);
    assert(o.item.y == 2);
    assert(o.label.len() == 5);
    assert(total(make(40)) == 42);
    total({ y: 2, x: 40 })
}
"#
        ),
        "Result: i32(42)"
    );
}

#[test]
fn structural_inference_and_blocks_keep_their_meaning() {
    let f = app_fixture("memobits-record-shape", "record-shape");
    assert_eq!(
        f.result(
            r#"
type P { x: i32 }
fn main() -> i32 {
    let a := { x: 41 };
    let b: P = { let n := a.x; { x: n + 1 } };
    b.x
}
"#
        ),
        "Result: i32(42)"
    );
}

#[test]
fn explicit_fields_run_in_order_and_cross_module_defaults_keep_declaration_scope() {
    let f = app_fixture("memobits-contextual-fields", "contextual-fields");
    f.write(
        "src/model.mb",
        r#"
fn seed() -> i32 { 21 }
pub type Pair { pub x: i32, pub y: i32 = seed() }
pub type Private { pub x: i32, y: i32 = seed() }
"#,
    );
    assert_eq!(
        f.result(
            r#"
use model::Pair;
fn seed() -> i32 { 0 }
fn main() -> i32 {
    var n := 0;
    let a: Pair = { y: { n += 1; n }, x: { n += 1; n } };
    assert(a.x == 2);
    assert(a.y == 1);
    let b: Pair = { x: 21 };
    b.x + b.y
}
"#
        ),
        "Result: i32(42)"
    );
    f.rejects(
        "use model::Private; fn main() { let p: Private = { x: 21 }; }",
        "TE025",
        "private",
    );
}

#[test]
fn record_syntax_checks_nominal_identity_and_field_set() {
    let f = app_fixture("memobits-contextual-fail", "contextual-fail");
    for (body, code, message) in [
        ("let p: P = { x: 1 };", "TE023", "missing field"),
        ("let p: P = { x: 1, z: 2 };", "TE023", "no field"),
        (
            "let p: P = { x: 1, x: 2, y: 3 };",
            "TE023",
            "more than once",
        ),
        (
            "let a := { x: 1, y: 2 }; let b: P = a;",
            "TE002",
            "expected P",
        ),
        ("let p: P = {};", "TE002", "expected P"),
    ] {
        f.rejects(
            &format!("type P {{ x:i32, y:i32 }} fn main() {{ {body} }}"),
            code,
            message,
        );
    }
}

#[test]
fn branches_arms_and_closure_tails_distinguish_blocks_and_records() {
    let f = app_fixture("memobits-contextual-branches", "contextual-branches");
    assert_eq!(
        f.result(
            r#"
type P { x: i32, y: i32 = 2 }
fn main() -> i32 {
    let make := fn(x: i32) -> P { { x: x } };
    let p: P = if true { { x: 40 } } else { { x: 0 } };
    let q: P = match p.x {
        40 => { x: 40 },
        _ => { let n := 0; { x: n } },
    };
    let v := make(q.x);
    v.x + v.y
}
"#
        ),
        "Result: i32(42)"
    );
}
