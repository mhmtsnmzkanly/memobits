use memobits_diagnostics::SourceId;
use memobits_syntax::{parse, ItemKind};

fn function_names(source: &str) -> Vec<String> {
    let parsed = parse(SourceId(0), source);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    parsed
        .module
        .items
        .iter()
        .filter_map(|item| match &item.kind {
            ItemKind::Function { name, .. } => Some(name.clone()),
            _ => None,
        })
        .collect()
}

#[test]
fn receiverless_method_becomes_a_type_qualified_function() {
    let names = function_names(
        "type V { x: i32 } extend { fn make(x: i32) -> Self { V { x: x } } fn get(borrow self) -> i32 { self.x } }",
    );
    assert_eq!(names, ["V::make"]);
}

#[test]
fn generic_type_parameters_move_to_the_function() {
    let parsed = parse(
        SourceId(0),
        "type W<T> { v: T } extend { fn of(v: T) -> Self { W<T> { v: v } } }",
    );
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let ItemKind::Function {
        name,
        generic_parameters,
        ..
    } = &parsed.module.items.last().unwrap().kind
    else {
        panic!("expected the generated function");
    };
    assert_eq!(name, "W::of");
    assert_eq!(generic_parameters.len(), 1);
}

#[test]
fn interface_methods_still_need_a_receiver() {
    let parsed = parse(SourceId(0), "interface I { fn make() -> i32; }");
    assert_eq!(parsed.diagnostics.len(), 1);
    let parsed = parse(
        SourceId(0),
        "type V { x: i32 } extend V of I { fn make() -> i32 { 1 } }",
    );
    assert_eq!(parsed.diagnostics.len(), 1);
}

#[test]
fn associated_functions_need_a_local_type() {
    let parsed = parse(SourceId(0), "extend other::V { fn make() -> i32 { 1 } }");
    assert_eq!(parsed.diagnostics.len(), 1);
}
