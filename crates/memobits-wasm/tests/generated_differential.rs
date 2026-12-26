//! Bounded deterministic front-end and Core lowering checks.
use memobits_analysis::lower_module;
use memobits_diagnostics::SourceId;
use memobits_syntax::parse;
use std::collections::BTreeMap;
use wasmi::{Engine, Linker, Module, Store};
mod generated_cases;

fn run(source: &str) -> Result<i32, Vec<String>> {
    let parsed = parse(SourceId(0), source);
    if !parsed.diagnostics.is_empty() {
        return Err(parsed
            .diagnostics
            .iter()
            .map(|d| d.code.to_string())
            .collect());
    }
    let program = lower_module(&parsed.module, "generated", &["main".into()])
        .map_err(|ds| ds.iter().map(|d| d.code.to_string()).collect::<Vec<_>>())?;
    program.validate().expect("invalid generated IR");
    let diagnostics = memobits_ownership::check_ownership(&program);
    if !diagnostics.is_empty() {
        return Err(diagnostics.iter().map(|d| d.code.to_string()).collect());
    }
    let entry = program
        .functions
        .iter()
        .position(|f| f.path.name == "main")
        .unwrap();
    let wasm = memobits_wasm::compile(
        &program,
        &BTreeMap::from([("main".into(), memobits_ir::FunctionId(entry as u32))]),
    )
    .expect("Core lowering failed");
    wasmparser::validate(&wasm).expect("invalid Core Wasm");
    let engine = Engine::default();
    let module = Module::new(&engine, &wasm).unwrap();
    let mut store = Store::new(&engine, ());
    let instance = Linker::new(&engine)
        .instantiate_and_start(&mut store, &module)
        .unwrap();
    Ok(instance
        .get_typed_func::<(), i32>(&store, "main")
        .unwrap()
        .call(&mut store, ())
        .unwrap())
}

#[test]
fn generated_control_flow_and_ownership_match_host_reference() {
    for seed in 0..32i32 {
        let (body, expected) = generated_cases::case(seed);
        let source = format!(
            "{} fn main() -> i32 {{ {body} }}",
            generated_cases::DECLARATIONS
        );
        assert_eq!(run(&source), Ok(expected), "seed {seed}: {source}");
    }
}

#[test]
fn generated_invalid_programs_are_rejected_without_panics() {
    for seed in 0..16 {
        let cases = [
            (format!("fn main() -> i32 {{ {seed} + }}"), "SE002"),
            (
                format!("fn main() -> i32 {{ let x: bool = {seed}; 0 }}"),
                "TE002",
            ),
            (
                format!("fn main() -> i32 {{ let x := Box({seed}); let y := x; unbox(x) }}"),
                "BE001",
            ),
        ];
        for (source, expected) in cases {
            let codes = run(&source).expect_err(&source);
            assert!(codes.iter().any(|c| c == expected), "{source}: {codes:?}");
        }
    }
}

#[test]
fn bounded_token_mutations_do_not_panic_in_parser() {
    let tokens = [
        "fn", "main", "(", ")", "->", "i32", "{", "let", "x", ":=", "Box", "(", "42", ")", ";",
        "match", "x", "{", "_", "=>", "0", "}", "}",
    ];
    for index in 0..tokens.len() {
        for replacement in ["", "(", "}", "=>", "?", "λ"] {
            let mut mutated = tokens.to_vec();
            mutated[index] = replacement;
            let source = mutated.join(" ");
            let parsed = parse(SourceId(0), &source);
            if parsed.diagnostics.is_empty() {
                // Successful parses must also survive type checking and lowering.
                let _ =
                    memobits_analysis::lower_module(&parsed.module, "mutated", &["main".into()]);
            }
        }
    }
}
