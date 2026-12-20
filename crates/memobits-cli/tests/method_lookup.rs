mod common;
use common::Fixture;

fn project(source: &str) -> Fixture {
    let f = Fixture::new("method-lookup");
    f.write(
        "project.toml",
        "[package]\nname='lookup'\n[host.cli]\nentry='app::main'\n",
    );
    f.write("src/app.mb", source);
    f
}

fn check_result(f: &Fixture) {
    for args in [
        vec!["run"],
        vec!["build", "--core", "--output", "test.wasm"],
        vec!["run", "test.wasm"],
    ] {
        let result = f.run(&args);
        assert!(result.status.success(), "{result:?}");
        if args[0] == "run" {
            assert_eq!(result.stdout, b"Result: i32(42)\n");
        }
    }
}

#[test]
fn visible_enum_function_is_distinct_from_a_variant() {
    let f = project("use a; use a::E; fn main() -> i32 { match E::parse() { E::A => 42 } }");
    f.write(
        "src/a.mb",
        "pub type E [A] pub extend E { pub fn parse() -> E { E::A } }",
    );
    check_result(&f);
    f.write(
        "src/app.mb",
        "use a; use a::E; fn main() -> i32 { let x := E::missing(); 0 }",
    );
    let result = f.run(&["check"]);
    assert!(!result.status.success());
    assert!(
        String::from_utf8_lossy(&result.stderr).contains("ME006"),
        "{result:?}"
    );
}

#[test]
fn checked_chain_propagates_and_skips_missing_arguments() {
    check_result(&project(
        r#"
fn step(acc: u32, digit: u32) -> u32? {
    Some(acc.checked_mul(10u32)?.checked_add(digit)?)
}
fn increment(calls: share u32) -> u32 { calls++; 1 }
fn main() -> i32 {
    var calls := 0u32;
    let absent: u32? = None;
    let v := absent?.checked_add(increment(calls.share()));
    assert(calls == 0);
    assert((v ?? 7) == 7);
    assert((step(429496729, 6) ?? 7) == 7);
    assert((step(u32::MAX, 6) ?? 7) == 7);
    (step(4,2) ?? 0) as i32
}
"#,
    ));
}

#[test]
fn integer_methods_wrap_plain_results_and_read_projected_values() {
    check_result(&project(
        r#"
fn main() -> i32 {
    let byte: u8? = Some(255);
    let Some(parts) := byte?.overflowing_add(1) else { return 1; };
    assert(parts.1);
    assert(parts.0 == 0);
    let values: array<u8?, 2> = [Some(255), None];
    assert((values[0]?.wrapping_add(1) ?? 7) == 0);
    assert((values[1]?.count_ones() ?? 7) == 7);
    let n: i32? = Some(-42);
    assert((n?.abs() ?? 0) == 42);
    n?.checked_neg() ?? 0
}
"#,
    ));
}
