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

#[test]
fn binding_fallback_must_exit_and_can_skip_an_iteration() {
    let f = app_fixture("binding-fallback", "patterns");
    assert_eq!(
        f.result(
            r#"
type Event [Pair(i32, i32), Stop]
fn unpack(item: Event?) -> i32 {
    var Some(Event::Pair(a, b)) := item else { return 0; };
    a++;
    b++;
    a + b
}
fn main() -> i32 {
    var values: List<i32?> = [Some(1), None, Some(1)];
    var count := 0;
    loop i in 0..values.len() {
        let Some(n) := values[i] else { continue; };
        count += n;
    }
    assert(count == 2);
    assert(unpack(None) == 0);
    assert(unpack(Some(Event::Stop)) == 0);
    unpack(Some(Event::Pair(10, 30)))
}
"#
        ),
        "Result: i32(42)"
    );
    f.rejects(
        "fn main() -> i32 { let v: i32? = None; let Some(x) := v else { 42 }; x }",
        "TE013",
        "must exit",
    );
    f.rejects(
        "fn main() -> i32 { let v: i32? = None; let Some(x) := v else { return x; }; x }",
        "NE001",
        "unknown name 'x'",
    );
}

#[test]
fn fallback_cannot_depend_on_a_skipped_optional_argument() {
    let f = app_fixture("binding-optional", "patterns");
    f.rejects(
        r#"
type P { n: i32 }
extend P { fn add(borrow self, x: i32) -> i32 { self.n + x } }
fn main() -> i32 {
    let p: P? = None;
    let v: i32? = None;
    let Some(n) := v else { p?.add({ return 1; }); };
    n
}
"#,
        "TE013",
        "must exit",
    );
}

#[test]
fn binding_failure_keeps_outer_owner_visible() {
    let f = app_fixture("binding-owner", "patterns");
    assert_eq!(
        f.result(
            r#"
fn size(v: string?) -> i32 {
    let text := "old";
    let Some(text) := v else { return text.len() as i32; };
    text.len() as i32
}
fn main() -> i32 {
    assert(size(None) == 3);
    assert(size(Some("hello")) == 5);
    42
}
"#
        ),
        "Result: i32(42)"
    );
}
