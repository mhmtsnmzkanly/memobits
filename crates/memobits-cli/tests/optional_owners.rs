#[path = "common/app.rs"]
mod app_support;
mod common;
use app_support::app_fixture;

#[test]
fn optional_binding_moves_owned_text() {
    let f = app_fixture("optional-binding-moves-owned-text", "optional");
    assert_eq!(
        f.result(
            r#"
fn fetch() -> string? { let text := "1".concat("2"); Some(text) }
fn main() -> i32 { if let Some(s) := fetch() { return 40 + s.len() as i32; } 0 }
"#
        ),
        "Result: i32(42)"
    );
}

#[test]
fn propagated_list_replaces_existing_owner() {
    let f = app_fixture("propagated-list-replaces-existing-owner", "optional");
    assert_eq!(
        f.result(
            r#"
fn fetch() -> List<u32>? { let data: List<u32> = [1]; Some(data) }
fn go() -> i32? { var q: List<u32> = [2, 3]; q = fetch()?; Some(q.len() as i32) }
fn main() -> i32 { 41 + (go() ?? 0) }
"#
        ),
        "Result: i32(42)"
    );
}

#[test]
fn coalesced_field_retains_heap_text() {
    let f = app_fixture("coalesced-field-retains-heap-text", "optional");
    assert_eq!(
        f.result(
            r#"
type Ev { pub page: string }
fn opt_s() -> string? { let text := "ho".concat("me"); Some(text) }
fn make() -> Ev { Ev { page: opt_s() ?? "" } }
fn main() -> i32 { let e := make(); 38 + e.page.len() as i32 }
"#
        ),
        "Result: i32(42)"
    );
}

#[test]
fn coalesced_field_accepts_literal() {
    let f = app_fixture("coalesced-field-accepts-literal", "optional");
    assert_eq!(
        f.result(
            r#"
type Ev { pub page: string }
fn opt_s() -> string? { Some("home") }
fn make() -> Ev { Ev { page: opt_s() ?? "" } }
fn main() -> i32 { let e := make(); 38 + e.page.len() as i32 }
"#
        ),
        "Result: i32(42)"
    );
}

#[test]
fn temporary_coalesced_argument_lives_through_call() {
    let f = app_fixture(
        "temporary-coalesced-argument-lives-through-call",
        "optional",
    );
    assert_eq!(
        f.result(
            r#"
fn opt_s() -> string? { let text := "ho".concat("me"); Some(text) }
fn size(s: borrow string) -> i32 { s.len() as i32 }
fn main() -> i32 { 38 + size((opt_s() ?? "").borrow()) }
"#
        ),
        "Result: i32(42)"
    );
}

#[test]
fn coalesced_temporary_cannot_escape() {
    app_fixture("coalesced-escape", "optional").rejects(
        "fn main() -> i32 { let v: string? = None; let r := (v ?? \"x\").borrow(); r.len() as i32 }",
        "TE017", "");
}

#[test]
fn result_payload_replaces_list_only_on_success() {
    let f = app_fixture("result-list-replacement", "optional");
    assert_eq!(
        f.result(
            r#"
type Param { key: string }
fn fetch(ok: bool) -> List<Param> ! Error {
    if !ok { return Err(Error { code: 1 }); }
    let items: List<Param> = [Param { key: "ok" }];
    Ok(items)
}
fn go(ok: bool) -> u32 ! Error {
    var items: List<Param> = [];
    items = fetch(ok)?;
    Ok(items.len())
}
fn main() -> i32 {
    let first := match go(true) { Ok(n) => n, Err(_) => 0 };
    let second := match go(false) { Ok(_) => 0, Err(e) => e.code };
    assert(first == 1);
    assert(second == 1);
    42
}
"#
        ),
        "Result: i32(42)"
    );
}
