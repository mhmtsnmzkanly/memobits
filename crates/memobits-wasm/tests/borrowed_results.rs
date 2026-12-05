//! Returned String views are copied into caller-owned descriptor storage.
use memobits_analysis::lower_module;
use memobits_diagnostics::SourceId;
use memobits_ir::{FunctionId, Program};
use memobits_syntax::parse;
use memobits_wasm::compile;
use std::collections::BTreeMap;
use wasmi::{Engine, Linker, Module, Store};

fn lower(source: &str) -> Program {
    let parsed = parse(SourceId(0), source);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    lower_module(&parsed.module, "test", &["main".into()])
        .unwrap_or_else(|errors| panic!("{source}: {errors:?}"))
}

fn run(source: &str) -> i32 {
    let program = lower(source);
    let index = program
        .functions
        .iter()
        .position(|function| function.path.name == "main")
        .unwrap();
    let exports = BTreeMap::from([("main".to_owned(), FunctionId(index as u32))]);
    let wasm = compile(&program, &exports).unwrap_or_else(|error| panic!("{error:?}"));
    wasmparser::validate(&wasm).unwrap();
    let engine = Engine::default();
    let module = Module::new(&engine, &wasm[..]).unwrap();
    let mut store = Store::new(&engine, ());
    let instance = Linker::new(&engine)
        .instantiate_and_start(&mut store, &module)
        .unwrap();
    instance
        .get_typed_func::<(), i32>(&store, "main")
        .unwrap()
        .call(&mut store, ())
        .unwrap()
}

#[test]
fn returned_view_survives_the_callee_frame_and_preserves_utf8_range() {
    assert_eq!(
        run(
            "fn view(text: borrow string) -> (borrow string)? from text { \
                 let part := text.view(1, 3); part } \
             fn forward(text: borrow string) -> (borrow string)? from text { view(text) } \
             fn choose(text: borrow string, start: bool) -> (borrow string)? from text { \
                 if start { return text.view(0, 1); } text.view(1, 3) } \
             fn empty(text: borrow string) -> (borrow string)? from text { text.view(4, 5) } \
             fn main() -> i32 { let text := \"héo\"; \
                 let forwarded := match forward(text.borrow()) { \
                     Some(part) => if part.len() == 2 { 0 } else { 1 }, None => 2 }; \
                 let selected := match choose(text.borrow(), true) { \
                     Some(part) => if part.len() == 1 { 0 } else { 3 }, None => 4 }; \
                 let absent := match empty(text.borrow()) { Some(_) => 5, None => 0 }; \
                 forwarded + selected + absent }"
        ),
        0
    );
}

#[test]
fn returned_views_support_function_values_and_branch_joins() {
    assert_eq!(
        run(
            "fn view(text: borrow string) -> (borrow string)? from text { \
                 text.view(0, text.len()) } \
             fn choose_if(text: borrow string, first: bool) -> (borrow string)? from text { \
                 if first { text.view(0, 1) } else { text.view(1, 3) } } \
             fn choose_match(text: borrow string, first: bool) -> (borrow string)? from text { \
                 match first { true => text.view(0, 1), false => text.view(1, 3) } } \
             fn main() -> i32 { let text := \"héo\"; let get := view; \
                 let indirect := match get(text.borrow()) { \
                     Some(part) => if part.len() == 4 { 0 } else { 1 }, None => 2 }; \
                 let from_if := match choose_if(text.borrow(), true) { \
                     Some(part) => if part.len() == 1 { 0 } else { 3 }, None => 4 }; \
                 let from_match := match choose_match(text.borrow(), false) { \
                     Some(part) => if part.len() == 2 { 0 } else { 5 }, None => 6 }; \
                 indirect + from_if + from_match }"
        ),
        0
    );
}
