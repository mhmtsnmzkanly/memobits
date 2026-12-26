#[path = "common/app.rs"]
mod app_support;
mod common;

use app_support::app_fixture;

#[test]
fn checked_byte_ranges_are_private_and_require_compatible_loans() {
    let f = app_fixture("memobits-range", "ranges");
    f.write(
        "lib/project.toml",
        include_str!("fixtures/legacy-core/byte_io/project.toml"),
    );
    f.write(
        "lib/src/api.mb",
        include_str!("fixtures/legacy-core/byte_io/src/api.mb"),
    );
    f.write(
        "project.toml",
        r#"[package]
name = "ranges"
[host.cli]
allocator = "fixed"
entry = "app::main"

[dependencies.byte_io]
type = "source"
path = "lib"
import = ["api::ByteView", "api::ByteCursor"]

"#,
    );
    check_ranges(&f, "use byte_io; use byte_io::{ByteView, ByteCursor};");
}

#[test]
fn native_byte_ranges_preserve_privacy_and_loan_checks() {
    let f = app_fixture("memobits-core-ranges", "ranges");
    check_ranges(&f, "");
}

fn check_ranges(f: &common::Fixture, imports: &str) {
    let prelude = r#"fn main() -> i32 {
    var data: array<u8, 3> = [0; 3];
    var view: ByteView<3> = ByteView::all();
    var cursor := view.cursor();
"#;
    let prelude = format!("{imports}\n{prelude}");
    for (body, code, detail) in [
        (
            "let a := ByteView<3> { start: 0, end: 30 };",
            "TE025",
            "private",
        ),
        (
            "let a := ByteCursor<3> { next: 0, end: 30 };",
            "TE025",
            "private",
        ),
        ("view.end = 100;", "TE025", "private"),
        ("cursor.next = 100;", "TE025", "private"),
        (
            "cursor.read_word(data.borrow(), 100, false);",
            "TE007",
            "private",
        ),
        (
            "cursor.write_word(data.share(), 100, false, 0);",
            "TE007",
            "private",
        ),
        (
            "view.visit(data.borrow(), fn(byte) => { data[0] = 1; true });",
            "BE005",
            "borrowed",
        ),
        (
            "let smaller: array<u8, 1> = [1]; view.get(smaller.borrow(), 1);",
            "TE002",
            "expected borrow array",
        ),
        (
            "cursor.write_u8(data.borrow(), 1);",
            "TE017",
            "share parameter",
        ),
    ] {
        f.rejects(&format!("{prelude}    {body}\n    42\n}}"), code, detail);
    }
    let body = r#"
    assert(cursor.write_u16_be(data.share(), 0xABCD));
    assert(!cursor.write_u16_le(data.share(), 0x1234));
    assert(data[2] == 0);
    assert(cursor.write_u8(data.share(), 42));
    data[2] as i32
}"#;
    assert_eq!(f.result(&format!("{prelude}{body}")), "Result: i32(42)");
}

#[test]
fn byte_view_find_requires_matching_buffer_and_byte() {
    let f = app_fixture("memobits-core-byte-find", "ranges");
    let prelude = "fn main() -> i32 { let v: ByteView<3> = ByteView::all(); let a: array<u8, 2> = [0; 2]; let b: array<u8, 3> = [0; 3];";
    f.rejects(
        &format!("{prelude} v.find(a.borrow(), 0); 42 }}"),
        "TE002",
        "expected borrow array",
    );
    f.rejects(
        &format!("{prelude} let n: u32 = 256; v.find(b.borrow(), n); 42 }}"),
        "TE002",
        "expected u8",
    );
}

#[test]
fn inferred_core_receivers_retain_methods_across_modules() {
    let f = app_fixture("memobits-core-inferred", "ranges");
    f.write(
        "src/factory.mb",
        "pub fn make() -> ByteView<42> { ByteView::all() }",
    );
    assert_eq!(
        f.result("use factory::make; fn main() -> i32 { let view := make(); view.len() as i32 }"),
        "Result: i32(42)"
    );
    f.rejects(
        "use factory::make; fn main() -> i32 { let view := make(); view.end as i32 }",
        "TE025",
        "private",
    );
}

#[test]
fn core_types_in_contracts_and_aliases_resolve_in_the_declaring_module() {
    let f = app_fixture("memobits-core-contract", "ranges");
    f.write(
        "src/api.mb",
        r#"
pub type Packet = ByteView<4>;
pub interface Inspect {
    fn read(borrow self, view: borrow Packet) -> u32;
    fn size(borrow self, view: borrow ByteView<4>) -> u32;
}"#,
    );
    let source = r#"use api::Inspect;
type Reader { n: u32 }
extend Reader of Inspect {
    fn read(borrow self, view: borrow ByteView<4>) -> u32 { view.len() }
    fn size(borrow self, view: borrow ByteView<4>) -> u32 { view.len() }
}
fn main() -> i32 {
    let reader := Reader { n: 38 };
    let view: ByteView<4> = ByteView::all();
    (reader.n + reader.read(view.borrow()) of Inspect) as i32
}"#;
    assert_eq!(f.result(source), "Result: i32(42)");
}

#[test]
fn user_module_paths_win_over_implicit_core_names() {
    let f = app_fixture("memobits-core-module", "ranges");
    f.write("src/ByteView.mb", "pub fn answer() -> i32 { 42 }");
    for import in ["", "use ByteView;"] {
        assert_eq!(
            f.result(&format!(
                "{import} fn keep(x: ByteView<4>) {{}} fn main() -> i32 {{ ByteView::answer() }}"
            )),
            "Result: i32(42)"
        );
    }
}

#[test]
fn package_aliases_do_not_hide_core_types_inside_sibling_dependencies() {
    let f = app_fixture("memobits-sibling-alias", "ranges");
    f.write(
        "project.toml",
        r#"[package]
name="ranges"
[host.cli]
entry="app::main"
[dependencies.ByteView]
type="source"
path="first"
import=["api::answer"]
[dependencies.helper]
type="source"
path="helper"
import=["api::answer"]
"#,
    );
    for package in ["first", "helper"] {
        f.write(
            format!("{package}/project.toml"),
            format!("[package]\nname='{package}'\n[exports]\nanswer='api::answer'\n"),
        );
        f.write(format!("{package}/src/api.mb"), "pub fn answer() -> i32 { let view: ByteView<21> = ByteView::all(); view.len() as i32 }");
    }
    assert_eq!(f.result("use ByteView::answer; use helper::answer as other; fn main() -> i32 { answer() + other() }"), "Result: i32(42)");
    f.rejects(
        "use ByteView; fn main() -> i32 { ByteView::private() }",
        "ME002",
        "not a selected export",
    );
}

#[test]
fn root_functions_cannot_capture_a_dependency_core_constructor() {
    let f = app_fixture("memobits-core-constructor", "ranges");
    f.write(
        "project.toml",
        r#"[package]
name="ranges"
[host.cli]
entry="app::main"
[dependencies.helper]
type="source"
path="helper"
import=["api::answer"]
"#,
    );
    f.write("src/ByteView.mb", "pub fn all() -> i32 { 0 }");
    f.write(
        "helper/project.toml",
        "[package]\nname='helper'\n[exports]\nanswer='api::answer'\n",
    );
    f.write(
        "helper/src/api.mb",
        "pub fn answer() -> i32 { let v: ByteView<42> = ByteView::all(); v.len() as i32 }",
    );
    assert_eq!(
        f.result("use ByteView; use helper::answer; fn main() -> i32 { answer() }"),
        "Result: i32(42)"
    );
}
