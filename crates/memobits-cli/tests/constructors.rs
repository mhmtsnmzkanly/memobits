#[path = "common/app.rs"]
mod app_support;
mod common;
use app_support::app_fixture;

#[test]
fn constructors_forward_defaults_names_self_and_typed_errors() {
    let f = app_fixture("construct", "construct");
    assert_eq!(
        f.result(
            r#"
type Player { hp: i32, level: i32 } extend {
    fn construct(hp: i32 = 40, level: i32 = 2) -> Self { Player { hp, level } }
    fn guest() -> Self { Self() }
}
type Age { value: i32 }
extend Age {
    fn construct(value: i32) -> Self ! Error {
        if value < 0 { return Err(Error { code: 7 }); }
        Ok(Age { value })
    }
}
fn checked() -> i32 ! Error {
    let age := Age(42)?;
    Ok(age.value)
}
fn main() -> i32 {
    let a := Player();
    let named := Player::construct();
    assert(named.hp == 40);
    let b := Player(level: 10, hp: 11);
    let c := Player::guest();
    let d := Player(20);
    assert(a.hp == 40);
    assert(b.hp == 11);
    assert(b.level == 10);
    assert(c.level == 2);
    assert(d.level == 2);
    let bad := Age(-1);
    assert(bad.is_err());
    try checked() else { return 0; }
}
"#
        ),
        "Result: i32(42)"
    );
}

#[test]
fn constructor_visibility_alias_and_lexical_shadowing() {
    let f = app_fixture("construct-import", "construct");
    f.write("src/model.mb", "pub type P { pub value: i32 } extend P { pub fn construct(value: i32 = 42) -> Self { P { value } } }");
    assert_eq!(f.result("use model::P as Point; fn main() -> i32 { let p := Point(); let Point := fn(n: i32) -> i32 { n + 1 }; assert(Point(1) == 2); p.value }"), "Result: i32(42)");
    f.write("src/model.mb", "pub type P { pub value: i32 } extend P { fn construct(value: i32) -> Self { P { value } } }");
    f.rejects(
        "use model::P; fn main() -> i32 { let p := P(42); p.value }",
        "TE025",
        "private",
    );
    f.rejects(
        "type S {} extend S { fn construct() -> i32 { 42 } } fn main() -> i32 { S() }",
        "SE002",
        "Self",
    );
}

#[test]
fn generic_record_and_enum_constructors() {
    let f = app_fixture("construct-generic", "construct");
    assert_eq!(
        f.result(
            r#"
type Pair<T> { a: T, b: T } extend {
    fn construct(a: T, b: T) -> Self { Self { a, b } }
}
type Tint [Rgb(i32), Empty]
extend Tint { fn construct(n: i32) -> Self { Tint::Rgb(n) } }
fn main() -> i32 {
    let p := Pair<i32>(40, 2);
    match Tint(p.a + p.b) { Rgb(n) => n, Empty => 0 }
}
"#
        ),
        "Result: i32(42)"
    );
}
