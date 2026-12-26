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
