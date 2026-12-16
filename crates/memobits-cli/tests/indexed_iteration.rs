#[path = "common/app.rs"]
mod app_support;
mod common;
use app_support::app_fixture;

#[test]
fn index_tracks_source_with_shadowing_and_borrowed_elements() {
    let f = app_fixture("indexed-iteration", "indexed");
    assert_eq!(
        f.result(
            r#"
const pos: u32 = 99;
fn words() -> List<string> { ["hello", "a", "end"] }
fn main() -> i32 {
    var result := 0u32;
    loop pos, word in words() {
        if pos == 0 { continue; }
        result += pos * word.len();
    }
    assert(result == 7);
    assert(pos == 99);
    let empty: List<u32> = [];
    loop i, value in empty { return 0; }
    let values: array<i32, 2> = [5, 7];
    let scores: List<i32> = [loop i, value in values { value * (i as i32) }];
    scores[1] * 6
}
"#
        ),
        "Result: i32(42)"
    );
}

#[test]
fn index_has_a_distinct_immutable_body_local() {
    let f = app_fixture("indexed-errors", "indexed");
    for (source, code, text) in [
        ("loop i, i in xs {}", "SE002", "distinct"),
        ("loop i, v in xs { i++; }", "TE004", "immutable"),
        ("loop i, v in xs {} i;", "NE001", "unknown name"),
        ("loop i, v in 0..4 {}", "TE017", "array or List"),
        ("loop i, v in text {}", "TE017", "array or List"),
    ] {
        f.rejects(
            &format!("fn main() -> i32 {{ let xs := [1, 2]; let text := \"abc\"; {source} 0 }}"),
            code,
            text,
        );
    }
}
