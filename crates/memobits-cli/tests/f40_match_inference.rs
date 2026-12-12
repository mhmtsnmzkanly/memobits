//! Context for leading numeric match arms without out-of-order lowering.
#[path = "common/app.rs"]
mod app_support;
mod common;
use app_support::app_fixture;

#[test]
fn infer_from_generic_calls_blocks_and_later_arms() {
    let fixture = app_fixture("memobits-f40-inference", "f40");
    assert_eq!(
        fixture.result(
            r#"
type State [Empty, Full(u32), Other]
fn id<T>(value: T) -> T { value }
fn compute(state: State) -> u32 {
    let value := match state {
        State::Empty => 0,
        State::Other => 0 + 1,
        State::Full(n) => id(n) + 1,
    };
    value
}
fn main() -> u32 {
    let a := compute(State::Full(19));
    let b := match false { true => 0, false => { let value: u32 = 22; value } };
    a + b
}
"#
        ),
        "Result: u32(42)"
    );
}

#[test]
fn context_does_not_change_defaults_or_hide_type_errors() {
    let fixture = app_fixture("memobits-f40-errors", "f40");
    assert_eq!(
        fixture.result(
            r#"
fn main() -> i32 { let value := match false { true => 0, false => 1 + 2 }; value }
"#
        ),
        "Result: i32(3)"
    );
    fixture.rejects(
        r#"
fn value() -> u32 { 2 }
fn main() { let n := match true { true => 256, false => value() as u8 }; }
"#,
        "TE008",
        "256",
    );
    fixture.rejects(
        r#"fn main() { let n := match true { true => 0, false => 4294967296 + 0 }; }"#,
        "TE008",
        "4294967296",
    );
    fixture.rejects(
        r#"
fn value() -> u32 { 2 }
fn main() { let n := match true { true => 0i32, false => value() + 1 }; }
"#,
        "TE013",
        "u32",
    );
}

#[test]
fn inference_handles_generic_methods_and_nested_conditional_bodies() {
    let fixture = app_fixture("memobits-f40-generic-method", "f40");
    assert_eq!(
        fixture.result(
            r#"
type Meter { n: u32 } extend { fn read<T>(borrow self, ignored: T) -> u32 { self.n } }
type State [Empty, Full(Meter)]
fn main() -> u32 {
    let state := State::Full(Meter { n: 40 });
    let a := match state { State::Empty => 0, State::Full(m) => m.read(true) };
    let b := match false { true => 0, false => if true { 2 } else { 3u32 } };
    a + b
}
"#
        ),
        "Result: u32(42)"
    );
}

#[test]
fn inference_probe_does_not_leak_closure_or_specialization_state() {
    let fixture = app_fixture("memobits-f40-probe-isolation", "f40");
    assert_eq!(
        fixture.result(
            r#"
fn id<T>(value: T) -> T { value }
fn main() -> u32 {
    let base: u32 = 40;
    let value := match false {
        true => 0,
        false => { let get := fn() -> u32 { id(base) }; get() + 2 },
    };
    let after := fn() -> u32 { id(1u32) };
    value + after() - 1
}
"#
        ),
        "Result: u32(42)"
    );
}

#[test]
fn diverging_arm_does_not_hide_later_numeric_context() {
    let fixture = app_fixture("memobits-f40-diverge", "f40");
    assert_eq!(fixture.result(r#"
type State [Empty, Exit, Full(u32)]
fn id<T>(value: T) -> T { value }
fn value(state: State) -> u32 {
    let result := match state { State::Empty => 0, State::Exit => { return 5; }, State::Full(n) => id(n) + 2 };
    result
}
fn main() -> u32 { value(State::Full(40)) }
"#), "Result: u32(42)");
}
