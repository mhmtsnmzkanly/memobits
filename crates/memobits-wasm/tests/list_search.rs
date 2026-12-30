use memobits_analysis::lower_module;
use memobits_diagnostics::SourceId;
use memobits_ir::FunctionId;
use memobits_syntax::parse;
use std::collections::BTreeMap;
use wasmi::{Engine, Linker, Module, Store};
use wasmparser::{Operator, Parser, Payload};

#[test]
fn list_search_reads_descriptor_once_per_search() {
    let source = r#"
        fn has(items: borrow List<u8>) -> bool { items.contains(7) }
        fn main() -> u32 {
            var items: List<u8> = [];
            if has(items.borrow()) { return 10; }
            items.push(3);
            items.push(7);
            items.push(7);
            if !has(items.borrow()) { return 11; }
            let first: u32 = match items.index_of(7) { Some(i) => i, None => 12 };
            items.clear();
            if has(items.borrow()) { return 13; }
            match items.index_of(7) { Some(_) => 14, None => first }
        }
    "#;
    let parsed = parse(SourceId(0), source);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let program = lower_module(&parsed.module, "test", &["main".into()]).unwrap();
    let exports = BTreeMap::from([("main".into(), FunctionId(1))]);
    let wasm = memobits_wasm::compile(&program, &exports).unwrap();
    let engine = Engine::default();
    let module = Module::new(&engine, &wasm[..]).unwrap();
    let mut store = Store::new(&engine, ());
    let instance = Linker::new(&engine)
        .instantiate_and_start(&mut store, &module)
        .unwrap();
    let main = instance.get_typed_func::<(), i32>(&store, "main").unwrap();
    assert_eq!(main.call(&mut store, ()).unwrap(), 1);

    // The first function is a single-block borrowed byte search. Its only
    // full-width loads read the descriptor, before the search loop.
    let body = Parser::new(0)
        .parse_all(&wasm)
        .find_map(|payload| match payload.unwrap() {
            Payload::CodeSectionEntry(body) => Some(body),
            _ => None,
        })
        .unwrap();
    let mut loads = 0;
    let mut saw_loop = false;
    let mut saw_payload = false;
    for op in body.get_operators_reader().unwrap() {
        match op.unwrap() {
            Operator::Loop { .. } => saw_loop = true,
            Operator::I32Load { .. } => {
                assert!(!saw_loop);
                loads += 1;
            }
            Operator::I32Load8U { .. } => saw_payload = saw_loop,
            _ => {}
        }
    }
    assert_eq!(loads, 2);
    assert!(saw_payload);
}

#[test]
fn primitive_search_matches_first_position_and_rebuilds_identically() {
    // Exercise all storage widths, both layouts, a miss, duplicates and
    // both ends. The expected positions are independent of guest code.
    for ty in ["u8", "i16", "u32", "i64", "f32", "f64"] {
        let values = [7, 3, 3, 9];
        let literal = |n: i32| {
            if ty.starts_with('f') {
                format!("{n}.0")
            } else {
                n.to_string()
            }
        };
        let items = values.map(literal).join(", ");
        let mut source = format!(
            "fn main() -> i32 {{ let a: array<{ty}, 4> = [{items}]; let b: List<{ty}> = [{items}];"
        );
        for name in ["a", "b"] {
            for needle in [7, 3, 9, 8] {
                let expected = values.iter().position(|item| *item == needle);
                let n = literal(needle);
                source.push_str(&format!(
                    "if {name}.contains({n}) != {} {{ return -1; }}
                     let pos_{name}_{needle}: u32 = match {name}.index_of({n}) {{ Some(i) => i, None => 99 }};
                     if pos_{name}_{needle} != {} {{ return -2; }}",
                    expected.is_some(), expected.unwrap_or(99)
                ));
            }
        }
        source.push_str("42 }");
        let build = || {
            let parsed = parse(SourceId(0), &source);
            assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
            let program = lower_module(&parsed.module, "test", &["main".into()]).unwrap();
            let exports = BTreeMap::from([("main".into(), FunctionId(0))]);
            memobits_wasm::compile(&program, &exports).unwrap()
        };
        let wasm = build();
        assert_eq!(wasm, build(), "{ty}");
        let engine = Engine::default();
        let module = Module::new(&engine, &wasm[..]).unwrap();
        let mut store = Store::new(&engine, ());
        let instance = Linker::new(&engine)
            .instantiate_and_start(&mut store, &module)
            .unwrap();
        let main = instance.get_typed_func::<(), i32>(&store, "main").unwrap();
        assert_eq!(main.call(&mut store, ()).unwrap(), 42, "{ty}");
    }
}
