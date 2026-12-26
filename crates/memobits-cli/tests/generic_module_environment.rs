#[path = "common/app.rs"]
mod app_support;
mod common;
use app_support::app_fixture;

#[test]
fn specialization_uses_the_declaring_modules_private_names() {
    let f = app_fixture("generic-module-environment", "generic-environment");
    f.write("src/values.mb", "pub fn answer() -> i32 { 42 }");
    f.write(
        "src/util.mb",
        "use values::answer as helper; fn forward<T>(x:T) -> T { x } \
         pub fn run<T>(x:T) -> T { forward(x) } \
         pub fn answer_after<T>(x:T) -> T { forward(x) } \
         pub fn get_answer<T>(x:T) -> i32 { let _value := answer_after(x); helper() }",
    );
    assert_eq!(
        f.result(
            "use util::run; use util::get_answer; \
             fn forward(x:i32) -> i32 { 0 } fn helper() -> i32 { 0 } \
             fn main() -> i32 { assert(run(7) == 7); get_answer(true) }"
        ),
        "Result: i32(42)"
    );
}

#[test]
fn specialization_cannot_capture_a_caller_only_function() {
    let f = app_fixture("generic-module-caller-only", "generic-environment");
    f.write(
        "src/util.mb",
        "pub fn run<T>(x:T) -> i32 { caller_only() }",
    );
    f.rejects(
        "use util::run; fn caller_only() -> i32 { 42 } fn main() -> i32 { run(7) }",
        "NE001",
        "unknown name 'caller_only'",
    );
}
