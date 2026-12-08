//! FW-05: `loop if <bool> { ... }` (LANG-09) and postfix `?` (LANG-14).

#[path = "common/app.rs"]
mod app_support;
mod common;

use app_support::app_fixture;
use common::Fixture;

fn make_fixture() -> Fixture {
    app_fixture("memobits-fw05-control-flow", "fw05")
}

#[test]
fn loop_if_runs_and_cleans_up_from_source_and_wasm() {
    let fixture = make_fixture();
    assert_eq!(
        fixture.result(
            r#"
fn step(limit: i32) -> i32 {
    var i := 0;
    var acc := 0;
    loop if i < limit {
        let scratch := "loop".concat("!");
        i += 1;
        if i == 2 {
            continue;
        }
        if i == 5 {
            break;
        }
        acc += i + scratch.len() as i32 * 0;
    }
    acc
}

fn main() -> i32 {
    step(0) + step(10)
}
"#,
        ),
        "Result: i32(8)"
    );
}

#[test]
fn loop_if_rejects_non_bool_and_non_diverging_return() {
    let fixture = make_fixture();
    fixture.rejects(
        "fn main() -> i32 { loop if 1 { break; } 0 }\n",
        "TE002",
        "bool",
    );
    // Unlike `loop { ... }`, `loop if true { ... }` can complete normally and
    // therefore does not diverge.
    fixture.rejects(
        "fn helper() -> i32 { loop if true { } }\nfn main() -> i32 { 0 }\n",
        "TE002",
        "Unit",
    );
    fixture.rejects(
        "fn main() -> i32 { let x := loop if false { }; 0 }\n",
        "SE002",
        "",
    );
}

#[test]
fn postfix_propagate_runs_from_source_and_wasm() {
    let fixture = make_fixture();
    assert_eq!(
        fixture.result(
            r#"
use alloc::List;

fn opt_add(items: borrow List<i32>) -> i32? {
    let owned := "opt".concat("!");
    let a := items.get(0)?;
    let b := items.get(1)?;
    Some(a + b + owned.len() as i32 * 0)
}

fn make_res(flag: bool, x: i32) -> i32 ! Error {
    if flag { Ok(x) } else { Err(Error { code: 4 }) }
}

fn res_double(flag: bool, x: i32) -> i32 ! Error {
    let owned := "res".concat("!");
    let v := make_res(flag, x)?;
    let w: i32 ! Error = if v > 0 { Ok(v * 2) } else { Err(Error { code: 5 }) };
    Ok(w? + owned.len() as i32 * 0)
}

fn main() -> i32 {
    var empty: List<i32> = [];
    var full: List<i32> = [10, 12];
    let a := try opt_add(empty.borrow()) else { 1 };
    let b := try opt_add(full.borrow()) else { 0 };
    let c := try res_double(false, 5) else err { err.code as i32 };
    let d := try res_double(true, 7) else { 0 };
    a + b + c + d
}
"#,
        ),
        "Result: i32(41)"
    );
}

#[test]
fn postfix_propagate_rejects_mismatched_types() {
    let fixture = make_fixture();
    fixture.rejects(
        "fn f() -> i32? { let x := 42?; Some(x) }\nfn main() -> i32 { 0 }\n",
        "TE029",
        "`?` requires a `T ! E` or `T?` value",
    );
    fixture.rejects(
        "fn f(x: i32?) -> i32 ! Error { let v := x?; Ok(v) }\nfn main() -> i32 { 0 }\n",
        "TE007",
        "Option",
    );
    fixture.rejects(
        "fn f(x: i32 ! Error) -> i32? { let v := x?; Some(v) }\nfn main() -> i32 { 0 }\n",
        "TE007",
        "Result",
    );
    fixture.rejects(
        "fn f(x: i32 ! Error) -> i32 { x? }\nfn main() -> i32 { 0 }\n",
        "TE007",
        "Result",
    );
    fixture.rejects(
        r#"
type ErrorA : Error {}
type ErrorB : Error {}
fn f(x: i32 ! ErrorA) -> i32 ! ErrorB { Ok(x?) }
fn main() -> i32 { 0 }
"#,
        "TE002",
        "ErrorB",
    );
}
