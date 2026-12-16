#[path = "common/app.rs"]
mod app_support;
mod common;
use app_support::app_fixture;

#[test]
fn primitive_constants_without_module_constants() {
    let f = app_fixture("numeric-limits", "limits");
    assert_eq!(
        f.result(
            r#"
fn classify(x: u8) -> i32 { match x { u8::MAX => 42, _ => 0 } }
fn main() -> i32 {
    assert(i8::MIN == -128i8);
    assert(i16::MAX == 32767i16);
    assert(i32::MIN == -2147483648i32);
    assert(i64::MIN == -9223372036854775808i64);
    assert(u16::MIN == 0u16);
    assert(u32::MAX == 4294967295u32);
    assert(u64::MAX == 18446744073709551615u64);
    assert(f32::MIN == -f32::MAX);
    assert(f64::MIN == -f64::MAX);
    assert(f32::PI * 2.0f32 == f32::TAU);
    assert(f64::PI * 2.0f64 == f64::TAU);
    assert(1.0f32 + f32::EPSILON > 1.0f32);
    assert(1.0f64 + f64::EPSILON > 1.0f64);
    classify(255u8)
}
"#
        ),
        "Result: i32(42)"
    );
}

#[test]
fn primitive_constants_are_typed_and_checked() {
    let f = app_fixture("numeric-fold", "limits");
    assert_eq!(
        f.result("const VALUE: i8 = i8::MAX - 85i8; fn main() -> i32 { VALUE as i32 }"),
        "Result: i32(42)"
    );
    f.rejects(
        "const TOO_BIG: u8 = u8::MAX + 1u8; fn main() -> i32 { 42 }",
        "LE001",
        "overflow",
    );
}
