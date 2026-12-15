//! Per-instance evaluation in the declaring module.
#[path = "common/app.rs"]
mod app_support;
mod common;
use app_support::app_fixture;

#[test]
fn defaults_use_declaration_scope_and_only_fill_omitted_fields() {
    let f = app_fixture("memobits-default-fields", "default-fields");
    f.write(
        "src/records.mb",
        r#"
fn number() -> i32 { 40 }
fn trap() -> i32 { assert(false); 0 }
pub type Data { pub base: i32 = number(), pub delta: i32 = trap() }
pub type Alias = Data;
"#,
    );
    assert_eq!(
        f.result(
            r#"
use records::Alias as D;
fn number() -> i32 { 100 }
fn main() -> i32 {
    let first := D { delta: 1 };
    let second := records::Data { delta: 2 };
    assert(first.base == 40);
    second.base + second.delta
}
"#
        ),
        "Result: i32(42)"
    );
}

#[test]
fn defaults_make_independent_owners_and_support_nested_values() {
    let f = app_fixture("memobits-owned-fields", "owned-fields");
    assert_eq!(
        f.result(
            r#"
type Inner { n: i32 = 42 }
type Data { inner: Inner = Inner {}, items: List<i32> = [], text: string = "hello" }
fn main() -> i32 {
    var first := Data {};
    let second := Data {};
    first.items.push(7);
    assert(first.items.len() == 1);
    assert(second.items.len() == 0);
    assert(second.text.len() == 5);
    second.inner.n
}
"#
        ),
        "Result: i32(42)"
    );
}

#[test]
fn missing_required_duplicate_and_invalid_defaults_are_diagnosed() {
    let f = app_fixture("memobits-bad-fields", "bad-fields");
    f.rejects(
        "type P { a: i32, b: i32 = 2 } fn main() { let p := P {}; }",
        "TE023",
        "missing field(s) in 'P' literal: a",
    );
    f.rejects(
        "type P { a: i32 = 1 } fn main() { let p := P {a:1,a:2}; }",
        "TE023",
        "more than once",
    );
    f.rejects(
        "type P { a: i32 = true } fn main() { let p := P {a:1}; }",
        "TE002",
        "expected i32",
    );
    f.rejects(
        "type P { a: i32 = x } fn main() { let x := 1; let p := P {}; }",
        "NE001",
        "unknown name 'x'",
    );
}

#[test]
fn explicit_fields_precede_defaults_in_declaration_order() {
    let f = app_fixture("memobits-field-order", "field-order");
    for (fields, trap) in [
        ("x: divide(0)", "division by zero"),
        ("", "assertion failed"),
    ] {
        f.write(
            "src/app.mb",
            format!(
                r#"
fn divide(n: i32) -> i32 {{ 42 / n }}
fn fail() -> i32 {{ assert(false); 0 }}
type P {{ a: i32 = fail(), b: i32 = divide(0), x: i32 = 1 }}
fn main() -> i32 {{ let p := P {{ {fields} }}; p.x }}
"#
            ),
        );
        let built = f.run(&["build"]);
        assert!(
            built.status.success(),
            "{}",
            String::from_utf8_lossy(&built.stderr)
        );
        for args in [&["run"][..], &["run", "target/memobits/app.wasm"]] {
            let out = f.run(args);
            let stderr = String::from_utf8_lossy(&out.stderr);
            assert!(!out.status.success() && stderr.contains(trap), "{stderr}");
        }
    }
}

#[test]
fn generic_structs_pass_specialization_arguments_to_defaults() {
    let f = app_fixture("memobits-field-generic", "field-generic");
    assert_eq!(f.result("type Pair<T> { item: T, count: i32 = 42 } fn main() -> i32 { let p := Pair<bool> {item: true}; p.count }"), "Result: i32(42)");
}

#[test]
fn cross_module_aliases_preserve_generic_arguments_and_lexical_scope() {
    let f = app_fixture("memobits-default-alias", "default-alias");
    f.write(
        "src/other.mb",
        "pub type Tag; pub type P<T> { pub n: i32 = 42 } pub type A = P<Tag>;",
    );
    f.write("src/facade.mb", "pub use other::A as Exported;");
    assert_eq!(f.result("use other::A as other; fn main() -> i32 { let p := other {}; let q := facade::Exported {}; assert(p.n == q.n); p.n }"), "Result: i32(42)");
}

#[test]
fn generated_initializers_use_concrete_annotations_and_support_concat() {
    let f = app_fixture("memobits-default-annotation", "default-annotation");
    let msg = f.rejects(
        "type P { n: i32 = 1 } type P { n: i32 = 2 } fn main() {}",
        "ME005",
        "duplicate module binding",
    );
    assert!(!msg.contains("$default$"), "{msg}");
    assert_eq!(
        f.result(
            r#"
type P<T> { n: T = 42 }
type Outer<T> { p: P<T> = P<T> {}, label: string = "a".concat("b") }
fn main() -> i32 {
    let v := Outer<u64> {};
    assert(v.label.len() == 2);
    v.p.n as i32
}
"#
        ),
        "Result: i32(42)"
    );
    let msg = f.rejects(
        "type P<T> { n: i32 = 42 } fn main() -> i32 { let p := P {}; p.n }",
        "TE002",
        "requires 1 generic",
    );
    assert!(!msg.contains("$default$"), "{msg}");
    let msg = f.rejects(
        "type P { n: i32 = 1, n: i32 = 2 } fn main() {}",
        "NE005",
        "duplicate field",
    );
    assert!(!msg.contains("$default$"), "{msg}");
}
