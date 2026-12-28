//! Omitted direct arguments construct a fresh record in the declaration module.
#[path = "common/app.rs"]
mod app_support;
mod common;
use app_support::app_fixture;

#[test]
fn alias_calls_preserve_private_declaration_scope_and_field_defaults() {
    let f = app_fixture("record-argument-scope", "argument-scope");
    f.write(
        "src/settings.mb",
        r#"
fn number() -> i32 { 40 }
pub type Size { n:i32, delta:i32 = 2 }
pub fn width(size:Size = Size { n:number() }) -> i32 { size.n + size.delta }
"#,
    );
    // Both helpers have the same declaration and parameter indices.
    f.write(
        "src/other.mb",
        r#"
fn number() -> i32 { 7 }
pub type Size { n:i32 }
pub fn width(size:Size = { n:number() }) -> i32 { size.n }
"#,
    );
    f.write("src/api.mb", "pub use settings::width as measure;");
    assert_eq!(
        f.result(
            r#"
use api::measure as read_width;
type Size { n:bool }
fn number() -> i32 { 100 }
fn main() -> i32 {
    assert(settings::width() == 42);
    assert(other::width() == 7);
    read_width()
}
"#
        ),
        "Result: i32(42)"
    );
}

#[test]
fn default_owners_are_fresh_and_explicit_arguments_skip_initialization() {
    let f = app_fixture("record-argument-owners", "argument-owners");
    assert_eq!(
        f.result(
            r#"
type Batch { items:List<i32>, name:string }
fn fail() -> string { assert(false); "unreachable" }
fn measure(b:Batch = Batch { items:[], name:"ok" }) -> i32 {
    var local := b;
    assert(local.items.len() == 0);
    local.items.push(7);
    local.name.len() as i32
}
fn skip(b:Batch = Batch { items:[], name:fail() }) -> i32 { b.name.len() as i32 }
fn main() -> i32 {
    loop i in 0..1000 { assert(measure() == 2); }
    let n := skip(b:Batch { items:[], name:"four" });
    n * 10 + measure()
}
"#
        ),
        "Result: i32(42)"
    );
}

#[test]
fn invalid_defaults_fail_even_when_unused_and_loans_still_require_explicit_access() {
    let f = app_fixture("record-argument-errors", "argument-errors");
    f.write("src/settings.mb", "pub type Hidden { n:i32 }");
    for (source, code, message) in [
        (
            "type P { n:i32 } fn f(p:P = P { n:false }) {} fn main() { f(P { n:1 }); }",
            "TE002",
            "expected i32",
        ),
        (
            "type P { n:i32 } fn f(p:P = P {}) {} fn main() {}",
            "TE023",
            "missing field",
        ),
        (
            "use settings::Hidden; fn f(p:Hidden = Hidden { n:1 }) {} fn main() {}",
            "TE025",
            "private",
        ),
        (
            "type P { n:i32 } fn f(p:P = P { n:x }) {} fn main() { let x := 2; f(); }",
            "NE001",
            "unknown name 'x'",
        ),
        (
            "type P { n:i32 } fn f(p:borrow P = P { n:1 }) {} fn main() { f(); }",
            "TE017",
            "owned value",
        ),
    ] {
        let error = f.rejects(source, code, message);
        assert!(!error.contains("$default$"), "{error}");
    }
}
