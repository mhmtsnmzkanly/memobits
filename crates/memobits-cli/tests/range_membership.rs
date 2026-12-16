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
