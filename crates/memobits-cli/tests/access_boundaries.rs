#[path = "common/app.rs"]
mod app_support;
mod common;
use app_support::app_fixture;

#[test]
fn empty_list_uses_parameter_type() {
    let f = app_fixture("empty-list-uses-parameter-type", "access");
    assert_eq!(
        f.result(
            r#"
fn take(xs: List<u32>) -> u32 { xs.len() }
fn main() -> i32 { 42 + take([]) as i32 }
"#
        ),
        "Result: i32(42)"
    );
}

#[test]
fn shared_receiver_can_write_siblings() {
    let f = app_fixture("shared-receiver-can-write-siblings", "access");
    assert_eq!(
        f.result(
            r#"
type State { text: string, hits: u32 }
extend State { fn change(share self) { self.text = "new"; self.hits++; assert(self.hits == 1); } }
fn main() -> i32 { var s := State { text: "old", hits: 0 }; s.change(); 42 }
"#
        ),
        "Result: i32(42)"
    );
}

#[test]
fn borrowed_pattern_preserves_payload() {
    let f = app_fixture("borrowed-pattern-preserves-payload", "access");
    assert_eq!(
        f.result(
            r#"
fn check(viewer_id: borrow string?) -> bool? {
    let Some(uid) := viewer_id else { return None; };
    Some(uid.starts_with("u_"))
}
fn main() -> i32 { let id: string? = Some("u_a"); if check(id.borrow()) ?? false { 42 } else { 0 } }
"#
        ),
        "Result: i32(42)"
    );
}

#[test]
fn live_field_reborrow() {
    app_fixture("live-field-reborrow","access").rejects(r#"
type State { text: string, hits: u32 }
extend State { fn change(share self) { let live := self.text.borrow(); self.text = "new"; self.hits++; assert(live.len() > 0); } }
fn main() -> i32 { var s := State { text: "old", hits: 0 }; s.change(); 42 }
"#, "BE005", "while it is borrowed");
}

#[test]
fn borrowed_option() {
    app_fixture("borrowed-option", "access").rejects(
        r#"
fn check(viewer_id: borrow string?) -> bool? {
    let uid := viewer_id?;
    Some(uid.starts_with("u_"))
}
fn main() -> i32 { let id: string? = Some("u_a"); if check(id.borrow()) ?? false { 42 } else { 0 } }
"#,
        "TE017",
        "pattern",
    );
}

#[test]
fn borrowed_result() {
    app_fixture("borrowed-result", "access").rejects(
        r#"
fn check(v: borrow u32 ! Error) -> u32 ! Error { let n := v?; Ok(n) } fn main() -> i32 { 0 }
"#,
        "TE017",
        "pattern",
    );
}

#[test]
fn borrowed_match() {
    app_fixture("borrowed-match", "access").rejects(
        r#"
fn main() -> i32 {
 let buf: array<u8, 4> = [65; 4];
 let line := match buf.view_str(0, 4) { Some(s) => s, None => { return 1; } };
 line.len() as i32
}
"#,
        "TE017",
        "pattern binding",
    );
}

#[test]
fn constant_address() {
    app_fixture("constant-address", "access").rejects(
        r#"
const CODE: array<u8, 4> = [1, 2, 3, 4];
fn sum(xs: borrow array<u8, 4>) -> u32 { (xs[0] as u32) + (xs[3] as u32) }
fn main() -> i32 { sum(CODE.borrow()) as i32 }
"#,
        "TE017",
        "local first",
    );
}

#[test]
fn public_method_requires_public_extension() {
    let f = app_fixture("private-extension", "access");
    f.write(
        "src/cnf.mb",
        "pub type Cnf { pub count: u32 } extend Cnf { pub fn bump(share self) { self.count++; } }",
    );
    f.rejects(
        "use cnf; fn main() -> i32 { var v := cnf::Cnf { count: 0 }; v.bump(); 0 }",
        "TE007",
        "pub extend",
    );
}

#[test]
fn propagation_cannot_move_out_of_a_borrowed_owner() {
    let f = app_fixture("borrowed-projections", "access");
    for source in [
        r#"type State { optional: string? }
fn read(s: borrow State) -> u32? { let x := s.optional?; Some(x.len()) }
fn main() -> i32 { let s := State { optional: Some("ok") }; (read(s.borrow()) ?? 0) as i32 }"#,
        r#"fn read(items: borrow List<string?>) -> u32? { let x := items[0]?; Some(x.len()) }
fn main() -> i32 { let items: List<string?> = [Some("ok")]; (read(items.borrow()) ?? 0) as i32 }"#,
        r#"fn read(items: borrow List<u32?>) -> u32? { let x := items[0]?; Some(x) }
fn main() -> i32 { let items: List<u32?> = [Some(42)]; (read(items.borrow()) ?? 0) as i32 }"#,
    ] {
        f.rejects(source, "TE022", "partial moves");
    }
    f.rejects(
        "fn read(n: borrow i32) -> i32? { Some(n?) } fn main() -> i32 { 0 }",
        "TE029",
        "requires",
    );
}
