#[path = "common/app.rs"]
mod app_support;
mod common;
use app_support::app_fixture;

#[test]
fn updates_run_in_order_and_propagate_a_failed_base() {
    let f = app_fixture("update-order", "update");
    assert_eq!(
        f.result(
            r#"
type Settings { count: i32, level: i32 = 3 }
fn step(log: share List<i32>, n: i32) -> i32 { log.push(n); n }
fn load(log: share List<i32>, fail: bool) -> Settings ! Error {
    log.push(3);
    if fail { return Err(Error { code: 7 }); }
    Ok(Settings { count: 0, level: 40 })
}
fn update(log: share List<i32>, fail: bool) -> Settings ! Error {
    Ok(Settings { count: step(log, 2), ..load(log, fail)? })
}
fn main() -> i32 {
    var log: List<i32> = [];
    let s := try update(log.share(), false) else { return 0; };
    assert(log.len() == 2);
    assert(log[0] == 2);
    assert(log[1] == 3);
    let failed := update(log.share(), true);
    assert(failed.is_err());
    s.count + s.level
}
"#
        ),
        "Result: i32(42)"
    );
}

#[test]
fn replacing_owned_fields_keeps_omitted_owners() {
    let f = app_fixture("update-owners", "update");
    assert_eq!(
        f.result(
            r#"
type Row { title: string, values: List<i32> }
fn main() -> i32 {
    let row := Row { title: "old", values: [42] };
    let changed := Row { title: "replacement", ..row };
    assert(changed.title.len() == 11);
    changed.values[0]
}
"#
        ),
        "Result: i32(42)"
    );
}

#[test]
fn update_requires_a_unique_final_owned_base() {
    let f = app_fixture("update-diagnostics", "update");
    for (body, code, text) in [
        ("let t := S { ..s, x: 0 };", "SE002", "last"),
        ("let t := S { x: 1, x: 2, ..s };", "TE023", "more than once"),
        ("let t := S { x: 1, ..3 };", "TE002", "expected S"),
        ("let t := S { ..s }; return s.x;", "BE001", "move"),
    ] {
        f.rejects(
            &format!("type S {{ x: i32 }} fn main() -> i32 {{ let s := S {{ x: 1 }}; {body} 0 }}"),
            code,
            text,
        );
    }
}

#[test]
fn updated_views_retain_the_new_source_loan() {
    let f = app_fixture("update-view", "update");
    f.rejects(
        r#"
type R { view: (borrow string)? }
fn main() -> i32 {
    var a := "hello";
    let r := R { view: None };
    let t := R { view: a.view(0,2), ..r };
    a.push_str("!");
    match t.view { Some(v) => v.len() as i32, None => 0 }
}
"#,
        "BE005",
        "borrow",
    );
}

#[test]
fn generic_context_and_borrowed_base() {
    let f = app_fixture("update-context", "update");
    assert_eq!(f.result("type S<T> { a: T, b: T } fn main() -> i32 { let s := S<i32> { a: 1, b: 2 }; let t: S<i32> = { a: 40, ..s }; t.a + t.b }"), "Result: i32(42)");
    f.rejects(
        "type S { x: i32 } fn bad(s: borrow S) -> S { S { ..s } } fn main() -> i32 { 0 }",
        "TE017",
        "reference",
    );
}

#[test]
fn omitted_private_fields_still_require_construction_visibility() {
    let f = app_fixture("update-private", "update");
    f.write(
        "src/other.mb",
        "pub type S { pub x: i32, y: i32 } pub fn make() -> S { S { x: 1, y: 2 } }",
    );
    f.rejects(
        "use other::{S,make}; fn main() -> i32 { let t := S { x: 3, ..make() }; t.x }",
        "TE025",
        "private",
    );
}

#[test]
fn updating_a_view_writes_the_record_and_releases_only_the_replaced_loan() {
    let f = app_fixture("update-view-holder", "update");
    assert_eq!(
        f.result(
            r#"
type R { view: (borrow string)?, tag: i32 }
fn main() -> i32 {
    var old := "old";
    let r := R { view: old.view(0, 1), tag: 40 };
    let text := "xy";
    let t := R { view: text.view(0, 2), ..r };
    old.push_str("!");
    match t.view { Some(v) => t.tag + v.len() as i32, None => 0 }
}
"#
        ),
        "Result: i32(42)"
    );
    f.rejects(
        r#"
type R { view: (borrow string)?, tag: i32 }
fn main() -> i32 {
    var text := "xy";
    let r := R { view: text.view(0, 2), tag: 40 };
    let t := R { tag: 41, ..r };
    text.push_str("!");
    match t.view { Some(v) => v.len() as i32, None => 0 }
}
"#,
        "BE005",
        "borrow",
    );
}

#[test]
fn replacing_one_view_retains_the_sibling_and_incoming_loans() {
    let f = app_fixture("update-view-array", "update");
    let source = |binding: &str, init: &str, write: &str, index: u32| {
        format!(
            r#"
fn make(a: borrow string) -> array<(borrow string)?, 2> from a {{
    [a.view(0, 1), a.view(0, 1)]
}}
fn main() -> i32 {{
    var a := "a";
    {binding} b := "b";
    var r := {init};
    let old := replace(r[0], b.view(0, 1));
    {write}
    match r[{index}] {{ Some(v) => v.len() as i32, None => 0 }}
}}
"#
        )
    };
    for init in ["make(a.borrow())", "[a.view(0, 1), a.view(0, 1)]"] {
        for binding in ["let", "var"] {
            f.rejects(
                &source(binding, init, r#"a.push_str("!");"#, 1),
                "BE005",
                "borrow",
            );
        }
        f.rejects(
            &source("var", init, r#"b.push_str("!");"#, 0),
            "BE005",
            "borrow",
        );
        assert_eq!(f.result(&source("let", init, "", 0)), "Result: i32(1)");
        let dynamic =
            source("let", init, r#"a.push_str("!");"#, 1).replace("r[0]", "r[a.len() - 1]");
        f.rejects(&dynamic, "BE005", "borrow");
    }
    for (target, field) in [("a", "right"), ("b", "left")] {
        f.rejects(
            &format!(
                r#"
type R {{ left: (borrow string)?, right: (borrow string)? }}
fn main() -> i32 {{
    var a := "a";
    var b := "b";
    let r := R {{ left: a.view(0, 1), right: a.view(0, 1) }};
    let t := R {{ left: b.view(0, 1), ..r }};
    {target}.push_str("!");
    match t.{field} {{ Some(v) => v.len() as i32, None => 0 }}
}}
"#
            ),
            "BE005",
            "borrow",
        );
    }
}

#[test]
fn update_lends_an_immutable_byte_buffer_without_writing_it() {
    let f = app_fixture("update-view-bytes", "update");
    let source = r#"
type R { view: (borrow string)? }
fn main() -> i32 {
    let bytes: array<u8, 1> = [97];
    let r := R { view: None };
    let t := R { view: bytes.view_str(0, 1), ..r };
    match t.view { Some(v) => v.len() as i32, None => 0 }
}
"#;
    assert_eq!(f.result(source), "Result: i32(1)");
    f.rejects(
        &source
            .replace("let bytes", "var bytes")
            .replace("match t.view", "bytes[0] = 98; match t.view"),
        "BE005",
        "borrow",
    );
}

#[test]
fn view_stores_and_pattern_bindings_keep_their_source_live() {
    let f = app_fixture("update-view-store", "update");
    for (init, place) in [
        ("[a.view(0, 1), a.view(0, 1)]", "r[0]"),
        ("R { view: a.view(0, 1) }", "r.view"),
    ] {
        let source = |body: &str| {
            format!(
                r#"
type R {{ view: (borrow string)? }}
fn main() -> i32 {{
    var a := "a";
    var b := "b";
    var r := {init};
    {body}
}}
"#
            )
        };
        let read = format!("match {place} {{ Some(v) => v.len() as i32, None => 0 }}");
        let assign = format!("{place} = b.view(0, 1);");
        assert_eq!(
            f.result(&source(&format!("{assign} {read}"))),
            "Result: i32(1)"
        );
        f.rejects(
            &source(&format!(r#"{assign} b.push_str("!"); {read}"#)),
            "BE005",
            "borrow",
        );
        f.rejects(
            &source(&format!(
                r#"let Some(v) := {place} else {{ return 0; }};
                a.push_str("!");
                v.len() as i32"#
            )),
            "BE005",
            "borrow",
        );
        f.rejects(
            &source(&read.replace("v.len() as i32", r#"{ a.push_str("!"); v.len() as i32 }"#)),
            "BE005",
            "borrow",
        );
    }
}

#[test]
fn projected_view_source_cannot_be_mistaken_for_its_destination() {
    let f = app_fixture("update-view-projected", "update");
    let source = r#"
type R { view: (borrow string)? }
type S { text: string, view: (borrow string)? }
fn main() -> i32 {
    let s := S { text: "source", view: None };
    let r := R { view: None };
    let t := R { view: s.text.view(0, 1), ..r };
    match t.view { Some(v) => v.len() as i32, None => 0 }
}
"#;
    assert_eq!(f.result(source), "Result: i32(1)");
    f.rejects(
        &source
            .replace("let s", "var s")
            .replace("match t.view", r#"s.text = "x"; match t.view"#),
        "BE005",
        "borrow",
    );
}

#[test]
fn repeated_view_stores_cannot_outlive_the_source() {
    let f = app_fixture("update-view-repeat", "update");
    for replace in ["", "let old := replace(r[0], b.view(0, 1));"] {
        let source = format!(
            r#"
fn main() -> i32 {{
    var a := "a";
    let b := "b";
    var r: array<(borrow string)?, 2> = [a.view(0, 1); 2];
    {replace}
    a.push_str("!");
    match r[1] {{ Some(v) => v.len() as i32, None => 0 }}
}}
"#
        );
        // Re-entering the view site would overwrite a descriptor that
        // the first array element still needs, even without a later write.
        f.rejects(
            &source.replace(r#"a.push_str("!");"#, ""),
            "BE005",
            "borrow",
        );
        f.rejects(&source, "BE005", "borrow");
    }
}
