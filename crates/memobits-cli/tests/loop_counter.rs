#[path = "common/app.rs"]
mod app_support;
mod common;
use app_support::app_fixture;

#[test]
fn counters_are_local_to_each_body_and_reset_on_reentry() {
    let f = app_fixture("ordinal", "ordinal");
    assert_eq!(
        f.result(
            r#"
fn main() -> i32 {
    var sum := 0u32;
    loop n in 0..3 {
        let snapshot := loop_counter;
        let f := fn() -> u32 => snapshot;
        assert(f() == n as u32);
        loop item in [6, 7, 8] {
            assert(loop_counter == (item - 6) as u32);
            sum += loop_counter;
        }
        assert(loop_counter == snapshot);
    }
    loop n in 0..0 { assert(loop_counter != 0); }
    sum as i32
}
"#
        ),
        "Result: i32(9)"
    );
}

#[test]
fn counter_is_a_value_with_no_address_or_closure_capture() {
    let f = app_fixture("ordinal-invalid", "ordinal");
    f.rejects(
        "fn main() -> i32 { loop_counter as i32 }",
        "SE002",
        "loop_counter",
    );
    for statement in [
        "let n := loop_counter;",
        "loop { let f := fn() => loop_counter; break; }",
        "loop { loop_counter++; }",
        "loop { loop_counter = 2u32; }",
        "loop { let x := loop_counter.borrow(); }",
        "loop { let x := loop_counter.share(); }",
    ] {
        f.write(
            "src/app.mb",
            format!("fn main() -> i32 {{ {statement} 0 }}"),
        );
        let output = f.run(&["check"]);
        let error = String::from_utf8_lossy(&output.stderr);
        assert!(
            !output.status.success() && error.contains("error[") && !error.contains("TE018"),
            "{statement}: {error}"
        );
    }
}
