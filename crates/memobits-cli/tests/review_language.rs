#[path = "common/app.rs"]
mod app_support;
mod common;
use app_support::app_fixture;

#[test]
fn module_f32_literal_rounds_like_local_literal() {
    let f = app_fixture("review-f32", "rounding");
    assert_eq!(
        f.result("const VALUE: f32 = 1.0000000596046448; fn main() -> i32 { let local: f32 = 1.0000000596046448; if VALUE == local { 42 } else { 0 } }"),
        "Result: i32(42)"
    );
}

#[test]
fn extension_methods_receive_static_arithmetic_diagnostics() {
    let f = app_fixture("review-method", "methods");
    for (source, code, message) in [
        ("type Counter { count: i32 } extend Counter { fn divide(borrow self) -> i32 { self.count / 0 } } fn main() -> i32 { 42 }", "LE002", "zero"),
        ("type Counter { count: i32 } interface Divide { fn divide(borrow self) -> i32; } extend Counter of Divide { fn divide(borrow self) -> i32 { self.count / 0 } } fn main() -> i32 { 42 }", "LE002", "zero"),
        ("type Counter { count: i32 } extend Counter { fn shift(borrow self) -> i32 { self.count << 32u32 } } fn main() -> i32 { 42 }", "LE003", "shift count"),
        ("type Counter { count: i32 } extend Counter { fn overflow(borrow self) -> i32 { self.count + (2147483647 + 1) } } fn main() -> i32 { 42 }", "LE001", "overflow"),
    ] {
        f.rejects(source, code, message);
    }
}

#[test]
fn compound_shifts_check_folded_counts() {
    let f = app_fixture("review-shift", "shifts");
    for op in ["<<=", ">>="] {
        f.rejects(
            &format!("fn main() -> u32 {{ var bits: u32 = 1; bits {op} 64u32 / 2u32; bits }}"),
            "LE003",
            "shift count",
        );
    }
}

#[test]
fn compound_field_shifts_use_the_field_width() {
    let f = app_fixture("review-field-shift", "field_shifts");
    f.rejects(
        "type Bits { value: u8 } fn main() -> i32 { var bits := Bits { value: 1 }; bits.value <<= 16u32 / 2u32; 42 }",
        "LE003",
        "u8 shift count",
    );
}

#[test]
fn anonymous_functions_receive_static_arithmetic_diagnostics() {
    let f = app_fixture("review-closure", "closures");
    for (source, code, message) in [
        ("fn main() -> i32 { let f := fn(x: i32) -> i32 => x / 0; 42 }", "LE002", "zero"),
        ("fn main() -> i32 { let f := fn() { var bits: u32 = 1; bits <<= 32u32; }; 42 }", "LE003", "shift count"),
        ("fn main() -> i32 { let f := fn() { let g := fn() { var bits: u32 = 1; bits >>= 64u32 / 2u32; }; }; 42 }", "LE003", "shift count"),
    ] {
        f.rejects(source, code, message);
    }
}

#[test]
fn shared_integer_shift_rejects_out_of_range_count() {
    let f = app_fixture("review-share-shift", "shared_shifts");
    f.rejects(
        "fn main() -> u32 { var bits: u32 = 1; var r := bits.share(); r >>= 32u32; bits }",
        "LE003",
        "shift count",
    );
}

#[test]
fn type_only_analysis_preserves_shift_diagnostics() {
    let f = app_fixture("review-analysis-shift", "analysis_shifts");
    for count in ["32u32", "16u32 + 16u32", "64u32 / 2u32"] {
        f.write(
            "src/app.mb",
            format!("fn main() -> u32 {{ var bits: u32 = 1; bits <<= {count}; bits }}"),
        );
        let result = f.run(&["analyze-project"]);
        assert!(!result.status.success(), "{result:?}");
        assert!(
            String::from_utf8_lossy(&result.stderr).contains("LE003"),
            "{result:?}"
        );
    }
}

#[test]
fn folded_cast_shift_counts_use_nested_and_shared_target_types() {
    let f = app_fixture("review-cast-shift", "cast_shifts");
    for source in [
        "fn main() -> u32 { var bits: u32 = 1; var r := bits.share(); r >>= (32u64 as u32); bits }",
        "fn main() -> i32 { let f := fn() { let g := fn() { var bits: u32 = 1; bits <<= (32u64 as u32); }; }; 42 }",
    ] {
        f.rejects(source, "LE003", "u32 shift count");
    }
}
