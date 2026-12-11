//! Lazy function-result defaults on normal and early exits.
#[path = "common/app.rs"]
mod app_support;
mod common;

use app_support::app_fixture;

#[test]
fn defaults_execute_only_on_valueless_paths() {
    let fixture = app_fixture("memobits-lang06", "lang06");
    assert_eq!(
        fixture.result(
            r#"
fn tick(calls: share u32) -> u32 { calls = calls + 1; calls }
fn calculate(calls: share u32, mode: u32) -> u32 defaults tick(calls.share()) {
    if mode == 0 { return; }
    if mode == 1 { return 17; }
    if mode == 2 { 23 } else { return; }
}
fn normal(calls: share u32) -> u32 defaults tick(calls.share()) {}
fn main() -> u32 {
    var n: u32 = 0;
    let a := calculate(n.share(), 0);
    let b := calculate(n.share(), 1);
    let c := calculate(n.share(), 2);
    let d := calculate(n.share(), 3);
    let e := normal(n.share());
    a + b + c + d + e + n
}
"#
        ),
        "Result: u32(49)"
    );
}

#[test]
fn defaults_work_for_methods_closures_generics_and_owned_results() {
    let fixture = app_fixture("memobits-lang06-values", "lang06");
    assert_eq!(
        fixture.result(
            r#"
type Meter { value: u32 } extend { fn read(borrow self) -> u32 defaults self.value { return; } }
fn id<T>(value: T) -> T defaults value { return; }
fn make() -> string { let result := "he".concat("ap"); result }
fn text(early: bool) -> string defaults make() { if early { return; } "static" }
fn main() -> u32 {
    let meter := Meter { value: 11 };
    let captured: u32 = 9;
    let closure := fn() -> u32 defaults captured { return; };
    let dynamic := text(true);
    let literal := text(false);
    meter.read() + closure() + id(12u32) + dynamic.len() + literal.len()
}
"#
        ),
        "Result: u32(42)"
    );
}

#[test]
fn defaults_require_valid_types_and_do_not_leak_names_or_returns() {
    let fixture = app_fixture("memobits-lang06-errors", "lang06");
    fixture.rejects(
        "fn f() -> i32 defaults true {} fn main() {}",
        "TE002",
        "i32",
    );
    fixture.rejects(
        "fn f() -> i32 defaults local { let local := 1; } fn main() {}",
        "NE001",
        "local",
    );
    fixture.rejects(
        "fn f() -> i32 defaults { return; 1 } {} fn main() {}",
        "TE002",
        "i32",
    );
    fixture.rejects(
        "extern fn f() -> i32 defaults 1; fn main() {}",
        "SE002",
        "defaults",
    );
}

#[test]
fn defaults_do_not_recover_explicit_errors_or_evaluate_on_explicit_success() {
    let fixture = app_fixture("memobits-lang06-outcomes", "lang06");
    assert_eq!(
        fixture.result(
            r#"
fn fallback(calls: share u32) -> u32? { calls += 1; Some(9) }
fn calculate(calls: share u32, mode: u32) -> u32? defaults fallback(calls.share()) {
    if mode == 0 { return None; }
    if mode == 1 { return Some(7); }
    return;
}
fn main() -> u32 {
    var calls: u32 = 0;
    let a := calculate(calls.share(), 0);
    let b := calculate(calls.share(), 1);
    let c := calculate(calls.share(), 2);
    let first := match a { None => 1u32, Some(x) => x };
    let second := match b { None => 0u32, Some(x) => x };
    let third := match c { None => 0u32, Some(x) => x };
    first + second + third + calls
}
"#
        ),
        "Result: u32(18)"
    );
}

#[test]
fn default_expression_can_return_an_explicit_tuple() {
    let fixture = app_fixture("memobits-lang06-unit", "lang06");
    assert_eq!(
        fixture.result(
            r#"
fn effect(calls: share u32) -> () defaults { calls += 1; return (); } { return; }
fn main() -> u32 { var calls: u32 = 0; effect(calls.share()); calls }
"#
        ),
        "Result: u32(1)"
    );
}

#[test]
fn defaults_resolve_imported_calls_constants_and_generic_parameters() {
    let fixture = app_fixture("memobits-lang06-import", "lang06");
    fixture.write(
        "src/lib.mb",
        "pub const OFFSET: u32 = 2; pub fn add(a: u32, b: u32 = 4) -> u32 { a + b }",
    );
    assert_eq!(
        fixture.result(
            r#"
use lib::OFFSET;
use lib::add;
fn value<T>(x: T) -> T defaults x { return; }
fn compute(n: u32) -> u32 defaults add(n + OFFSET) { return; }
fn main() -> u32 { value(compute(36)) }
"#
        ),
        "Result: u32(42)"
    );
}

#[test]
fn default_does_not_replace_propagated_error() {
    let fixture = app_fixture("memobits-lang06-error-propagation", "lang06");
    assert_eq!(
        fixture.result(
            r#"
fn fail() -> u32 ! Error { Err(Error { code: 6 }) }
fn fallback(calls: share u32) -> u32 ! Error { calls += 1; Ok(9) }
fn compute(calls: share u32) -> u32 ! Error defaults fallback(calls.share()) {
    let value := fail()?;
    Ok(value)
}
fn main() -> u32 {
    var calls: u32 = 0;
    let outcome := compute(calls.share());
    let code := match outcome { Ok(value) => value, Err(error) => error.code };
    code + calls
}
"#
        ),
        "Result: u32(6)"
    );
}

#[test]
fn defaults_do_not_evaluate_before_explicit_values_or_divergence() {
    let fixture = app_fixture("memobits-lang06-lazy", "lang06");
    assert_eq!(
        fixture.result(
            r#"
fn bad() -> u32 { let zero: u32 = 0; 1 / zero }
fn explicit() -> u32 defaults bad() { return 42; }
fn main() -> u32 { explicit() }
"#
        ),
        "Result: u32(42)"
    );
    fixture.write(
        "src/app.mb",
        r#"
fn bad() -> u32 { let zero: u32 = 0; 1 / zero }
fn forever() -> u32 defaults bad() { loop {} }
fn main() -> u32 { forever() }
"#,
    );
    let run = fixture.run(&["run", "--fuel", "10000"]);
    assert!(!run.status.success());
    let error = String::from_utf8_lossy(&run.stderr);
    assert!(error.contains("fuel"), "{error}");
    assert!(!error.contains("division by zero"), "{error}");

    fixture.write(
        "src/app.mb",
        r#"
fn fallback() -> u32 { assert(false); 0 }
fn crash() -> u32 defaults fallback() { let zero: u32 = 0; 1 / zero }
fn main() -> u32 { crash() }
"#,
    );
    let run = fixture.run(&["run"]);
    assert!(!run.status.success());
    let error = String::from_utf8_lossy(&run.stderr);
    assert!(error.contains("division"), "{error}");
    assert!(!error.contains("assertion failed"), "{error}");
}
