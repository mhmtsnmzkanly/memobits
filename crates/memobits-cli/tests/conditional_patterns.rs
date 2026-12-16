#[path = "common/app.rs"]
mod app_support;
mod common;
use app_support::app_fixture;

#[test]
fn conditional_bindings_are_local_and_consume_once() {
    let f = app_fixture("conditional-patterns", "patterns");
    assert_eq!(
        f.result(
            r#"
type Item { score: i32 }
fn main() -> i32 {
    var items: List<Item> = [Item { score: 1 }, Item { score: 41 }];
    if var Some(item) := items.pop() {
        item.score++;
        assert(item.score == 42);
    } else { return 0; }
    assert(items.len() == 1);
    items.pop();
    if let Some(extra) := items.pop() { return extra.score; }
    let value: i32? = Some(40);
    let absent: i32? = None;
    if let Some(v) := absent { v } else if var Some(n) := value {
        n += 2;
        assert((value ?? 0) == 40);
        n
    } else { 0 }
}
"#
        ),
        "Result: i32(42)"
    );
}

#[test]
fn immutable_and_out_of_scope_bindings_are_rejected() {
    let f = app_fixture("conditional-scope", "patterns");
    f.rejects(
        "fn main() -> i32 { let v: i32? = Some(1); if let Some(n) := v { n++; } 0 }",
        "TE004",
        "immutable",
    );
    f.rejects(
        "fn main() -> i32 { let v: i32? = None; if var Some(n) := v {} else { return n; } 0 }",
        "NE001",
        "n",
    );
}

#[test]
fn var_does_not_grant_exclusive_access_to_a_borrow() {
    app_fixture("conditional-borrow", "patterns").rejects(
        "type Item { score: i32 } type Holder { item: Item? } fn check(h: borrow Holder) { if var Some(item) := h.item { item.score++; } } fn main() -> i32 { 42 }",
        "TE004",
        "borrow binding 'item'",
    );
}

#[test]
fn repeated_pattern_rechecks_after_continue_and_stops_on_mismatch() {
    let f = app_fixture("loop-patterns", "patterns");
    assert_eq!(
        f.result(
            r#"
type Event [Value(i32), Stop]
fn main() -> i32 {
    var events: List<Event> = [Event::Value(0), Event::Stop, Event::Value(41), Event::Value(1)];
    var total := 0;
    loop outer: var Some(Value(n)) := events.pop() {
        loop {
            if n == 1 { continue outer; }
            break;
        }
        n++;
        total += n;
    }
    assert(events.len() == 1);
    total
}
"#
        ),
        "Result: i32(42)"
    );
    f.rejects(
        "fn main() -> i32 { var xs: List<i32> = []; loop let Some(n) := xs.pop() { n++; } 0 }",
        "TE004",
        "immutable",
    );
}
