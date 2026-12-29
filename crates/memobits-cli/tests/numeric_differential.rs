//! Compare numeric boundaries in source, baseline Core and optimized Core.
mod common;
use common::Fixture;

#[test]
fn numeric_boundaries_agree_across_compilation_modes() {
    let f = Fixture::new("numeric-differential");
    f.write(
        "project.toml",
        "[package]\nname='numeric-differential'\n[host.cli]\nentry='app::main'\n",
    );
    f.write("src/app.mb", include_str!("numeric/boundaries.mb"));
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(
        String::from_utf8_lossy(&source.stdout).trim(),
        "Result: Ok(i32(42))"
    );
    assert!(source.stderr.is_empty());
    for flags in [
        &["build", "--core"][..],
        &["build", "--core", "--fold-constants", "--dead-code"][..],
    ] {
        let build = f.run(flags);
        assert!(build.status.success(), "{build:?}");
        let run = f.run(&["run", &f.app_path()]);
        assert!(run.status.success(), "{run:?}");
        assert_eq!(run.stdout, source.stdout);
        assert_eq!(run.stderr, source.stderr);
    }
}

#[test]
fn dynamic_division_by_zero_traps_in_both_modes() {
    let f = Fixture::new("numeric-zero");
    f.write(
        "project.toml",
        "[package]\nname='numeric-zero'\n[host.cli]\nentry='app::main'\n",
    );
    f.write(
        "src/app.mb",
        "fn divide(x: i64, y: i64) -> i64 { x / y } fn main() -> i32 { divide(1i64, 0i64) as i32 }",
    );
    let mut reference = None;
    for flags in [
        &["build", "--core"][..],
        &["build", "--core", "--fold-constants", "--dead-code"][..],
    ] {
        let build = f.run(flags);
        assert!(build.status.success(), "{build:?}");
        let run = f.run(&["run", &f.app_path()]);
        assert!(!run.status.success());
        assert!(
            String::from_utf8_lossy(&run.stderr).contains("error[RE007]: division by zero"),
            "{run:?}"
        );
        if let Some(previous) = &reference {
            let previous: &std::process::Output = previous;
            assert_eq!(run.status, previous.status);
            assert_eq!(run.stdout, previous.stdout);
            assert_eq!(run.stderr, previous.stderr);
        } else {
            reference = Some(run);
        }
    }
}

#[test]
fn negative_f32_rounding_is_used_in_static_integer_checks() {
    let f = Fixture::new("numeric-f32-static");
    f.write(
        "project.toml",
        "[package]\nname='numeric-f32-static'\n[host.cli]\nentry='app::main'\n",
    );
    f.write(
        "src/app.mb",
        "fn main() -> i32 { ((-16777217f32) as i32) + -2130706432i32 }",
    );
    let result = f.run(&["check"]);
    assert!(result.status.success(), "{result:?}");
    f.write(
        "src/app.mb",
        "fn main() -> i32 { ((-16777217f32) as i32) + -2130706432i32 - 1i32 }",
    );
    let result = f.run(&["check"]);
    assert!(!result.status.success());
    assert!(
        String::from_utf8_lossy(&result.stderr).contains("error[LE001]"),
        "{result:?}"
    );
}

#[test]
fn float_arithmetic_in_static_integer_divisors() {
    let f = Fixture::new("numeric-float-divisors");
    f.write(
        "project.toml",
        "[package]\nname='numeric-float-divisors'\n[host.cli]\nentry='app::main'\n",
    );
    for (divisor, zero) in [
        ("(1.0f32 - 1.0f32) as i32", true),
        ("(16777216.0f32 + 1.0 - 16777216.0f32) as i32", true),
        ("(16777216f32 + 1f32 - 16777216f32) as i32", true),
        ("(16777216f64 + 1f64 - 16777216f64) as i32", false),
        ("(16777216.0f32 + 2.0f32 - 16777216.0f32) as i32", false),
        ("(0.5 * 1.999) as i32", true),
        ("(0.5 * 2.0) as i32", false),
        ("(0.0f64 / 0.0f64) as i32", true),
        ("((1.0f32 / -0.0f32) as u32) as i32", true),
        ("((1.0f32 / 0.0f32) as i32) - 2147483647", true),
        ("(1.0f32 / 0.0f32) as i32", false),
    ] {
        f.write(
            "src/app.mb",
            &format!("fn main() -> i32 {{ 1 / ({divisor}) }}"),
        );
        let check = f.run(&["check"]);
        assert_eq!(check.status.success(), !zero, "{divisor}: {check:?}");
        assert_eq!(
            String::from_utf8_lossy(&check.stderr)
                .matches("error[LE002]")
                .count(),
            usize::from(zero),
            "{divisor}: {check:?}"
        );
    }
    f.write(
        "src/app.mb",
        "fn divide(x: f32) -> i32 { 1 / ((x - 1.0f32) as i32) } fn main() -> i32 { divide(1.0f32) }",
    );
    let check = f.run(&["check"]);
    assert!(check.status.success(), "{check:?}");
    let run = f.run(&["run"]);
    assert!(!run.status.success());
    assert!(
        String::from_utf8_lossy(&run.stderr).contains("error[RE007]"),
        "{run:?}"
    );
}

#[test]
fn primitive_result_does_not_impose_primitive_rules_on_an_overload() {
    let f = Fixture::new("numeric-custom-div");
    f.write(
        "project.toml",
        "[package]\nname='custom-div'\n[host.cli]\nentry='app::main'\n",
    );
    f.write(
        "src/app.mb",
        r#"use core::ops::{Div, Rem};
type D { value: i32 }
extend D of Div {
    type Rhs = i32;
    type Output = i32;
    fn div(self, rhs: i32) -> i32 { self.value + rhs }
}
extend D of Rem {
    type Rhs = i32;
    type Output = i32;
    fn rem(self, rhs: i32) -> i32 { self.value - rhs }
}
fn main() -> i32 {
    let d := D { value: 42 };
    let r := D { value: 42 };
    assert(r % 0 == 42);
    d / ((1.0f32 - 1.0f32) as i32)
}"#,
    );
    let run = f.run(&["run"]);
    assert!(run.status.success(), "{run:?}");
    assert_eq!(run.stdout, b"Result: i32(42)\n");
}
