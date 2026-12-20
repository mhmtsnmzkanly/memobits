#[path = "common/app.rs"]
mod app_support;
mod common;
use app_support::app_fixture;

#[test]
fn updates_use_compound_assignment_and_evaluate_a_place_once() {
    let f = app_fixture("memobits-postfix", "postfix");
    assert_eq!(
        f.result(
            r#"
use core::ops::AddAssign;
type Counter { value: u32 }
extend Counter of AddAssign {
    type Rhs = u32;
    fn add_assign(share self, rhs: u32) { self.value += rhs * 2; }
}
type Point { x: i32 }
fn index(calls: share i32) -> i32 { calls++; 0 }
fn main() -> i32 {
    var tally := Counter { value: 3 };
    tally++;
    assert(tally.value == 5);
    var a: u8 = 0, b: i64 = -2;
    a++;
    b--;
    assert(a == 1 && b == -3);
    var calls := 0, values: List<i32> = [41];
    values[index(calls.share())]++;
    assert(calls == 1);
    var point := Point { x: 3 };
    point.x--;
    assert(point.x == 2);
    let x := 4;
    assert(x--x == 8);
    assert(x++x == 8);
    assert(--x == 4);
    values[0]
}
"#
        ),
        "Result: i32(42)"
    );
}

#[test]
fn invalid_updates_retain_compound_diagnostics() {
    let f = app_fixture("memobits-updates-invalid", "invalid");
    for (body, code) in [
        ("let x := 1; x++;", "TE004"),
        ("1--;", "TE006"),
        ("var x := 1.5f; x++;", "TE002"),
        ("var x := true; x++;", "TE002"),
        ("var x := 1; let y := x++;", "SE002"),
    ] {
        f.rejects(&format!("fn main() {{ {body} }}"), code, "");
    }
}

#[test]
fn checked_updates_trap_in_source_and_wasm() {
    let f = app_fixture("memobits-updates-overflow", "overflow");
    for (initial, update) in [(255, "++"), (0, "--")] {
        f.write(
            "src/app.mb",
            format!("fn main() -> u8 {{ var n: u8 = {initial}; n{update}; n }}"),
        );
        assert!(f.run(&["build", "--core"]).status.success());
        for args in [&["run"][..], &["run", "target/cli/overflow.wasm"]] {
            let output = f.run(args);
            assert!(!output.status.success());
            let error = String::from_utf8_lossy(&output.stderr);
            assert!(
                error.contains("RE007") && error.contains("overflow"),
                "{error}"
            );
        }
    }
}
