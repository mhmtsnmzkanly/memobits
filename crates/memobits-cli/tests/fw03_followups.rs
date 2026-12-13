//! FW-03 follow-ups:
//! - TE024 hint when calling an associated function via `value.name(...)`
//! - TE007 hint for `u32 as char` suggesting `char::from_u32(...)`
//! - LANG-12 string literal in generic `borrow T` parameters (`unknown_type`)
//! - LANG-10 reading a payload-free enum by value from a `borrow` parameter
//! - ME006 hint for `List<T>::new()` / `alloc::List::new`

#[path = "common/app.rs"]
mod app_support;
mod common;

use app_support::app_fixture;
use common::Fixture;

fn make_fixture() -> Fixture {
    app_fixture("memobits-fw03-followups", "fw03_followups")
}

#[test]
fn associated_function_dot_call_reports_type_colon_hint() {
    let fixture = make_fixture();
    fixture.rejects(
        r#"
type Point { x: i32, y: i32 } extend {
    fn origin() -> Point { Point { x: 0, y: 0 } }
}
fn main() -> i32 {
    let p := Point::origin();
    let _ := p.origin();
    0
}
"#,
        "TE024",
        "Point::origin(...)",
    );
    fixture.rejects(
        r#"
fn main() -> i32 {
    let ch := 'a';
    let _ := ch.from_u32(65u32);
    0
}
"#,
        "TE024",
        "char::from_u32(...)",
    );
}

#[test]
fn disallowed_u32_as_char_cast_suggests_char_from_u32() {
    let fixture = make_fixture();
    fixture.rejects(
        "fn main() -> i32 { let _ := 65u32 as char; 0 }\n",
        "TE007",
        "char::from_u32",
    );
    fixture.rejects(
        "const C: char = 65u32 as char;\nfn main() -> i32 { 0 }\n",
        "TE007",
        "char::from_u32",
    );
}

#[test]
fn generic_borrow_parameter_accepts_string_literal_only() {
    let fixture = make_fixture();
    assert_eq!(
        fixture.result(
            r#"
interface Measure {
    fn score(borrow self) -> i32;
}
extend string of Measure {
    fn score(borrow self) -> i32 { self.len() as i32 }
}
fn measure<T>(value: borrow T) -> i32 where T: Measure {
    value.score() of Measure
}
fn main() -> i32 {
    measure("hello")
}
"#,
        ),
        "Result: i32(5)"
    );
    fixture.rejects(
        r#"
interface Measure {
    fn score(borrow self) -> i32;
}
extend string of Measure {
    fn score(borrow self) -> i32 { self.len() as i32 }
}
fn measure<T>(value: borrow T) -> i32 where T: Measure {
    value.score() of Measure
}
fn main() -> i32 {
    let text := "hi".concat("!");
    measure(text)
}
"#,
        "TE017",
        "borrow",
    );
}

#[test]
fn payload_free_enum_can_be_copied_from_borrow_parameter() {
    let fixture = make_fixture();
    assert_eq!(
        fixture.result(
            r#"
type Color [Red, Green, Blue]

fn clone_color(c: borrow Color) -> Color {
    c
}

fn take_color(c: Color) -> i32 {
    match c {
        Color::Red => 10,
        Color::Green => 20,
        Color::Blue => 30,
    }
}

fn main() -> i32 {
    let c := Color::Green;
    let copied: Color = c.borrow();
    take_color(clone_color(c.borrow())) + take_color(copied)
}
"#,
        ),
        "Result: i32(40)"
    );
}

#[test]
fn list_new_reports_helpful_me006_hint() {
    let fixture = make_fixture();
    fixture.rejects(
        r#"
use alloc::List;
fn main() -> i32 {
    let items := List::new();
    0
}
"#,
        "ME006",
        "create a List with `[]`",
    );
    fixture.rejects(
        r#"
use alloc;
fn main() -> i32 {
    let items := alloc::List::new();
    0
}
"#,
        "ME006",
        "create a List with `[]`",
    );
}

#[test]
fn removed_alloc_collection_paths_suggest_the_core_spellings() {
    let fixture = make_fixture();
    let stderr = fixture.rejects(
        r#"
fn queue(value: alloc::Queue<i32>) -> i32 { 0 }
fn set(value: alloc::IntSet) -> i32 { 0 }
fn map(value: alloc::IntMap<string>) -> i32 { 0 }
fn main() -> i32 { 0 }
"#,
        "ME006",
        "use `Queue<T>` without an `alloc` import",
    );
    assert!(
        stderr.contains("use `IntSet` without an `alloc` import"),
        "{stderr}"
    );
    assert!(
        stderr.contains("use `IntMap<V>` without an `alloc` import"),
        "{stderr}"
    );
}

#[test]
fn integer_collection_migration_hints_require_u32_keys() {
    let fixture = make_fixture();
    fixture.rejects(
        "fn set(value: alloc::Set<u32>) {}\nfn main() -> i32 { 0 }\n",
        "ME006",
        "use `IntSet` for `u32` keys",
    );
    fixture.rejects(
        "fn map(value: alloc::Map<u32, string>) {}\nfn main() -> i32 { 0 }\n",
        "ME006",
        "use `IntMap<V>` for `u32` keys",
    );

    let non_u32_set = fixture.rejects(
        "fn set(value: alloc::Set<i32>) {}\nfn main() -> i32 { 0 }\n",
        "ME006",
        "definition 'alloc::Set' does not exist",
    );
    assert!(!non_u32_set.contains("IntSet"), "{non_u32_set}");
    let non_u32_map = fixture.rejects(
        "fn map(value: alloc::Map<string, i32>) {}\nfn main() -> i32 { 0 }\n",
        "ME006",
        "definition 'alloc::Map' does not exist",
    );
    assert!(!non_u32_map.contains("IntMap"), "{non_u32_map}");

    let unrelated = fixture.rejects(
        "fn value(items: alloc::Deque<i32>) {}\nfn main() -> i32 { 0 }\n",
        "ME006",
        "definition 'alloc::Deque' does not exist",
    );
    assert!(!unrelated.contains("Queue"), "{unrelated}");
    assert!(!unrelated.contains("IntSet"), "{unrelated}");
    assert!(!unrelated.contains("IntMap"), "{unrelated}");
}

#[test]
fn unrelated_same_name_nominal_mismatch_keeps_its_existing_message() {
    let fixture = make_fixture();
    fixture.write("src/left.mb", "pub type Sample { value: i32 }\n");
    fixture.write("src/right.mb", "pub type Sample { value: i32 }\n");
    let stderr = fixture.rejects(
        "use left::Sample as Expected;\nuse right::Sample as Actual;\nfn main() -> i32 { let _: Expected = Actual { value: 1 }; 0 }\n",
        "TE002",
        "expected Sample, found Sample",
    );
    assert!(!stderr.contains("same displayed name"), "{stderr}");
}
