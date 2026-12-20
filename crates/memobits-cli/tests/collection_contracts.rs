//! G5 comparison of ordinary interfaces with custom collection operators.
#[path = "common/app.rs"]
mod app_support;
mod common;
use app_support::app_fixture;

#[test]
fn checked_access_and_early_cursor_exit_preserve_state() {
    let f = app_fixture("collection-contracts", "window");
    assert_eq!(
        f.result(
            r#"
const WIDTH: u32 = 3;
interface ReadAt { fn at(borrow self, index: u32) -> u32?; }
interface WriteAt { fn put(share self, index: u32, value: u32) -> bool; }
type Window { items: array<u32, WIDTH>, cursor: u32 } extend {
    fn ReadAt::at(borrow self, index: u32) -> u32? {
        if index >= WIDTH { return None; }
        Some(self.items[index])
    }
    fn WriteAt::put(share self, index: u32, value: u32) -> bool {
        if index >= WIDTH { return false; }
        self.items[index] = value;
        true
    }
    fn next(share self) -> u32? {
        let value := self.ReadAt::at(self.cursor)?;
        self.cursor += 1;
        Some(value)
    }
}
fn read<T>(source: borrow T, index: u32) -> u32? where T: ReadAt {
    source.ReadAt::at(index)
}
fn main() -> i32 {
    var w := Window { items: [10, 20, 30], cursor: 0 };
    assert(!w.WriteAt::put(3, 1));
    assert(w.WriteAt::put(1, 32));
    assert((read(w.borrow(), 3) ?? 99) == 99);
    var total: u32 = 0;
    loop let Some(value) := w.next() {
        total += value;
        if loop_counter == 1 { break; }
    }
    assert(w.cursor == 2);
    assert(w.WriteAt::put(2, 42));
    assert((w.next() ?? 0) == total);
    assert((w.next() ?? 0) == 0);
    total as i32
}
"#
        ),
        "Result: i32(42)"
    );
}
