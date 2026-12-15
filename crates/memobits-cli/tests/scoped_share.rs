//! Exclusive primitive places may be shared only for the duration of a call.
#[path = "common/app.rs"]
mod app_support;
mod common;
use app_support::app_fixture;

#[test]
fn projection_shares_update_named_owners_and_forwarded_references() {
    let f = app_fixture("memobits-scoped-share", "scoped-share");
    assert_eq!(
        f.result(
            r#"
type Record { n: i32 }
fn inc(n: share i32) { n += 1; }
fn bump(record: share Record) { inc(record.n.share()); }
fn apply(n: share i32, cb: borrow fn(share i32)) { cb(n); }
fn main() -> i32 {
    var p := Record { n: 39 };
    bump(p.share());
    inc(p.n.share());
    var a := [[40, 41]];
    inc(a[0][1].share());
    assert(a[0][1] == 42);
    var pair := (1, 41);
    apply(pair.1.share(), inc);
    assert(pair.1 == 42);
    var xs: List<i32> = [41];
    inc(xs[0].share());
    assert(xs[0] == 42);
    inc(p.n.share());
    p.n
}
"#
        ),
        "Result: i32(42)"
    );
}

#[test]
fn primitive_places_reject_conflicts_escapes_and_immutable_owners() {
    let f = app_fixture("memobits-scoped-share-fail", "scoped-share-fail");
    for (body, code, message) in [
        (
            "let r := a[0].share();",
            "TE017",
            "immediate share argument",
        ),
        ("let b := [1]; change(b[0].share());", "TE017", "mutable"),
        ("two(a[0].share(), a[0].share());", "BE005", ""),
        ("mixed(a[0].share(), a[0].borrow());", "BE005", ""),
        (
            "let old := a[0].borrow(); change(a[0].share()); old.copy();",
            "BE005",
            "",
        ),
    ] {
        f.rejects(
            &format!(
                "fn change(n: share i32) {{ n = 42; }}
          fn two(x: share i32, y: share i32) {{ x = y.copy(); }}
          fn mixed(x: share i32, y: borrow i32) {{ x = y.copy(); }}
          fn main() {{ var a := [1, 2]; {body} }}"
            ),
            code,
            message,
        );
    }
}

#[test]
fn explicit_interface_selection_cannot_strengthen_a_borrow() {
    let f = app_fixture("memobits-share-method", "share-method");
    f.rejects(
        r#"
interface Writer { fn write(share self); }
type S { n: i32 }
extend S of Writer { fn write(share self) { self.n = 42; } }
fn f(s: borrow S) { s.write() of Writer; }
fn main() {}
"#,
        "TE017",
        "cannot call a share method",
    );
}
