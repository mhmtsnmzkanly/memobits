#[path = "common/app.rs"]
mod app_support;
mod common;

use app_support::app_fixture;

#[test]
fn checked_byte_ranges_are_private_and_require_compatible_loans() {
    let f = app_fixture("memobits-range", "ranges");
    f.write(
        "lib/project.toml",
        include_str!("../../../libraries/byte_io/project.toml"),
    );
    f.write(
        "lib/src/api.mb",
        include_str!("../../../libraries/byte_io/src/api.mb"),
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
    let prelude = r#"use byte_io;
use byte_io::{ByteView, ByteCursor};

fn main() -> i32 {
    var data: array<u8, 3> = [0; 3];
    var view: ByteView<3> = ByteView::all();
    var cursor := view.cursor();
"#;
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
