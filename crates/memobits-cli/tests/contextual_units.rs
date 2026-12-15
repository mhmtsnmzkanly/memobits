//! Contextual unit variants preserve the expected enum's nominal identity.
#[path = "common/app.rs"]
mod app_support;
mod common;
use app_support::app_fixture;

#[test]
fn imported_units_in_annotations_calls_and_equality() {
    let f = app_fixture("memobits-units", "units");
    f.write(
        "src/colors.mb",
        "pub type Color [Red, Blue] pub type Shade = Color;",
    );
    assert_eq!(
        f.result(
            r#"
use colors::Shade as Paint;
type Other [Red, Blue]
fn color() -> Paint { Red }
fn is_blue(c: Paint) -> bool { c == Blue }
fn main() -> i32 {
    let c: Paint = Red;
    let d: Other = Blue;
    assert(c == Red);
    assert(Blue != c);
    assert(Red == color());
    assert(d == Other::Blue);
    assert(is_blue(Blue));
    let Red := Paint::Blue;
    assert(c != Red);
    42
}
"#
        ),
        "Result: i32(42)"
    );
}

#[test]
fn unknown_or_ambiguous_units_still_need_a_qualifier() {
    let f = app_fixture("memobits-ambiguous", "ambiguous");
    f.write("src/colors.mb", "pub type Color [Red, Blue, Mix(i32)]");
    f.rejects(
        "use colors::Color; fn main() -> i32 { let c := Red; 0 }",
        "TE005",
        "qualify",
    );
    f.rejects(
        "use colors::Color; fn main() -> i32 { let c: Color = Unknown; 0 }",
        "NE001",
        "Unknown",
    );
    f.rejects(
        "use colors::Color; fn main() -> i32 { let c: Color = Mix(1); 0 }",
        "NE001",
        "Mix",
    );
    f.rejects(
        "type A [On, Off] type B [On, Off] fn main() -> i32 { let b: B = A::On; 0 }",
        "TE002",
        "expected B, found A",
    );
}

#[test]
fn a_unit_name_does_not_enable_an_imported_payload_call() {
    let f = app_fixture("memobits-payload", "payload");
    f.write(
        "src/colors.mb",
        "pub type A [Ready] pub type B [Ready(i32)]",
    );
    f.rejects(
        "use colors::{A, B}; fn main() -> i32 { let b: B = Ready(42); 0 }",
        "NE001",
        "Ready",
    );
}

#[test]
fn nominal_units_can_share_prelude_spellings() {
    let f = app_fixture("memobits-unit-prelude", "unit-prelude");
    assert_eq!(f.result("type E [None, Some] fn main() -> i32 { let e: E = None; assert(e == None); assert(Some != e); 42 }"), "Result: i32(42)");
}

#[test]
fn short_forms_require_the_selected_enum_to_be_visible() {
    let f = app_fixture("memobits-unit-visibility", "unit-visibility");
    f.write(
        "src/other.mb",
        "pub type A [On, Off] pub type B [On, Off] pub fn make() -> B { B::On }",
    );
    f.rejects(
        "use other::{A, make}; fn main() -> i32 { if On == make() { 42 } else { 0 } }",
        "TE005",
        "qualify",
    );
    assert_eq!(
        f.result("use other::make; fn main() -> i32 { match make() { On => 42, Off => 0 } }"),
        "Result: i32(42)"
    );
    f.write("src/app.mb", "use other::A; test fn On() {} test fn context() { let a: A = On; assert(a == On); } fn main() -> i32 { 42 }");
    let out = f.run(&["test"]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
}
