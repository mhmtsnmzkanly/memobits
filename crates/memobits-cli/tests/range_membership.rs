#[path = "common/app.rs"]
mod app_support;
mod common;
use app_support::app_fixture;

#[test]
fn membership_snapshots_in_source_order_even_below_the_lower_bound() {
    let f = app_fixture("membership", "membership");
    assert_eq!(
        f.result(
            r#"
fn record(log: share List<i32>, n: i32) -> i32 {
    log.push(n);
    n
}
fn bounds() -> RangeInclusive<i32> { -2..=2 }
fn contains(r: borrow RangeInclusive<i32>, n: i32) -> bool { n in r }
fn main() -> i32 {
    var log: List<i32> = [];
    let hit := record(log.share(), 1) in record(log.share(), 2)..record(log.share(), 3);
    assert(!hit);
    assert(log.len() == 3);
    assert(log[0] == 1);
    assert(log[1] == 2);
    assert(log[2] == 3);
    var r := bounds();
    assert(contains(r.borrow(), 2));
    assert(-2 in r);
    r.end = 4;
    assert(4 in r);
    assert(!(4 in bounds()));
    if 0 in -1..1 && 42 in 42..=42 { 42 } else { 0 }
}
"#
        ),
        "Result: i32(42)"
    );
}

#[test]
fn membership_requires_a_compatible_range() {
    let f = app_fixture("membership-errors", "membership");
    for (expr, code, text) in [
        ("2 in 3", "TE017", "integer range"),
        ("2u32 in 0i32..3i32", "TE002", "i32"),
        ("1 in 0..3..4", "SE002", "chained"),
    ] {
        f.rejects(
            &format!("fn main() -> i32 {{ let v := {expr}; 0 }}"),
            code,
            text,
        );
    }
}

#[test]
fn collection_membership_captures_values_before_borrowing_or_creating_the_receiver() {
    let f = app_fixture("membership-order", "membership");
    assert_eq!(
        f.result(
            r#"
fn replace(n: share i32) -> List<i32> { n = 7; let xs: List<i32> = [42]; xs }
fn needle(log: share List<i32>) -> i32 { log.push(1); 42 }
fn supply(log: share List<i32>) -> List<i32> {
    log.push(2);
    let items: List<i32> = [42];
    items
}
fn read(items: borrow List<i32>) -> bool { 42 in items }
fn main() -> i32 {
    var log: List<i32> = [];
    assert(needle(log.share()) in supply(log.share()));
    assert(log.len() == 2);
    assert(log[0] == 1);
    assert(log[1] == 2);
    assert(needle(log.share()) not in log);
    log.push(42);
    assert(read(log.borrow()));
    var old := 42;
    assert(old in replace(old.share()));
    assert(old == 7);
    let floats: array<f32, 2> = [1.5, 2.5];
    assert(1.5 in floats);
    let boxed := Box(log);
    assert(42 in boxed);
    let not := 42;
    let ids: array<u8, 2> = [3, 4];
    assert(1 + 2 in ids && 5 not in ids);
    assert(not not in 0..42);
    assert(!(not not in 0..=42));
    let flags := [false, true];
    assert(false in flags);
    let empty: array<i32, 0> = [];
    assert(42 not in empty);
    not
}
"#
        ),
        "Result: i32(42)"
    );
}

#[test]
fn invalid_membership_is_diagnosed_before_lowering() {
    let f = app_fixture("membership-types", "membership");
    for (expr, code) in [
        ("3i32 in ids", "TE002"),
        ("false not in ids", "TE002"),
        ("1 in names", "TE017"),
        ("1 not ids", "SE002"),
    ] {
        f.rejects(&format!("fn main() -> i32 {{ let ids: array<u8, 2> = [1, 2]; let names: List<string> = []; let found := {expr}; 0 }}"), code, code);
    }
}

#[test]
fn inventory_can_supply_a_borrowing_membership_contract_without_operator_dispatch() {
    let f = app_fixture("membership-contract", "membership");
    assert_eq!(
        f.result(
            r#"
interface Contains<T> { fn contains(borrow self, needle: borrow T) -> bool; }
type Inventory { ids: array<u32, 3> } extend {
    fn Contains<u32>::contains(borrow self, needle: borrow u32) -> bool {
        self.ids.contains(needle)
    }
}
fn member<C, T>(needle: borrow T, values: borrow C) -> bool where C: Contains<T> {
    values.Contains<T>::contains(needle)
}
fn main() -> i32 {
    var items := Inventory { ids: [7u32, 9u32, 42u32] };
    let key: u32 = 42;
    assert(member(key.borrow(), items.borrow()));
    items.ids[2] = 10;
    assert(!member(key.borrow(), items.borrow()));
    key as i32
}
"#
        ),
        "Result: i32(42)"
    );
}

#[test]
fn temporary_membership_lists_release_the_fixed_pool_after_each_search() {
    let f = app_fixture("membership-cleanup", "membership");
    f.write("project.toml", "[package]\nname='membership'\n[host.cli]\nentry='app::main'\nallocator='fixed'\nfixed_heap_pages=1\n");
    assert_eq!(
        f.result(
            r#"
fn ids() -> List<u32> { let xs: List<u32> = [1, 2, 3, 42]; xs }
fn main() -> i32 {
    loop i in 0..4096 {
        assert(42 in ids());
        assert(0 not in ids());
    }
    42
}
"#
        ),
        "Result: i32(42)"
    );
}
