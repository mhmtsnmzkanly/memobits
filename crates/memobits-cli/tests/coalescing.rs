//! Optional coalescing evaluates each selected operand once.
#[path = "common/app.rs"]
mod app_support;
mod common;
use app_support::app_fixture;

#[test]
fn fallback_is_lazy_and_right_associative() {
    let f = app_fixture("memobits-coalesce", "coalesce");
    assert_eq!(
        f.result(
            r#"
fn fail() -> i32 { assert(false); 0 }
fn main() -> i32 {
    let a: i32? = None;
    let b: i32? = Some(42);
    assert((a ?? 20 + 22) == 42);
    assert((b??0) == 42);
    a ?? b ?? fail()
}
"#
        ),
        "Result: i32(42)"
    );
}

#[test]
fn payload_and_fallback_receive_context() {
    let f = app_fixture("memobits-coalesce-context", "coalesce-context");
    assert_eq!(
        f.result(
            r#"
fn small() -> u8 { Some(42) ?? 1 }
fn main() -> i32 {
    let n: u8 = None ?? 42;
    let text := "a".concat("b");
    let s: string? = Some(text);
    let result := s ?? "c";
    assert(result.len() == 2);
    assert(small() == n);
    n as i32
}
"#
        ),
        "Result: i32(42)"
    );
}

#[test]
fn coalescing_requires_an_optional_and_matching_fallback() {
    let f = app_fixture("memobits-coalesce-bad", "coalesce-bad");
    f.rejects("fn main() -> i32 { 1 ?? 2 }", "TE029", "optional");
    f.rejects(
        "fn main() { let n: i32? = None; let x := n ?? false; }",
        "TE013",
        "fallback",
    );
}

#[test]
fn left_is_evaluated_once_and_consecutive_propagation_is_preserved() {
    let f = app_fixture("memobits-coalesce-once", "coalesce-once");
    assert_eq!(
        f.result(
            r#"
fn propagate(v: i32??) -> i32? { Some(v?? + 1) }
fn main() -> i32 {
    var calls := 0;
    let get := fn() -> i32? { calls += 1; Some(41) };
    let v := get() ?? 0;
    assert(calls == 1);
    let nested: i32?? = Some(Some(v));
    propagate(nested) ?? -1
}
"#
        ),
        "Result: i32(42)"
    );
}

#[test]
fn intrinsic_arms_ignore_shadowing_and_fallback_accepts_contextual_words() {
    let f = app_fixture("memobits-coalesce-shadow", "coalesce-shadow");
    assert_eq!(
        f.result(
            r#"
fn main() -> i32 {
    let n: i32? = None;
    let v: i32? = Some(42);
    let Some := 1;
    let None := 2;
    let step := 42;
    let reversed := 21;
    let of := 42;
    assert((n ?? of) == 42);
    assert((n ?? reversed) == 21);
    assert((v ?? Some) == 42);
    n ?? step
}
"#
        ),
        "Result: i32(42)"
    );
}

#[test]
fn list_fallback_and_nested_optional_unwrap_one_level() {
    let f = app_fixture("memobits-coalesce-list", "coalesce-list");
    assert_eq!(
        f.result(
            r#"
fn main() -> i32 {
    let n: List<i32>? = None;
    let r := n ?? [42];
    let outer: i32?? = Some(None);
    let inner: i32? = outer ?? Some(0);
    inner ?? r[0]
}
"#
        ),
        "Result: i32(42)"
    );
    f.rejects(
        "fn main() -> i32 { let r: i32 ! Error = Ok(42); r ?? 1 }",
        "TE029",
        "optional",
    );
}
