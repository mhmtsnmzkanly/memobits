use memobits_analysis::lower_module;
use memobits_diagnostics::SourceId;
use memobits_ir::FunctionId;
use memobits_syntax::parse;
use std::collections::BTreeMap;

fn pages(source: &str, entry: u32) -> u32 {
    let parsed = parse(SourceId(0), source);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let program = lower_module(&parsed.module, "test", &["main".into()]).unwrap();
    memobits_wasm::estimate_fixed_heap_pages(
        &program,
        &BTreeMap::from([("main".into(), FunctionId(entry))]),
    )
    .unwrap()
}

#[test]
fn forwarded_capacity_counts_repeated_call_sites() {
    let direct = "fn make(n: u32) -> List<u32> { List::with_capacity(n) } \
        fn main() -> u32 { let a := make(20000); let b := make(20000); a.len() + b.len() }";
    let forwarded = "fn make(n: u32) -> List<u32> { List::with_capacity(n) } \
        fn forward(n: u32) -> List<u32> { make(n) } \
        fn main() -> u32 { let a := forward(20000); let b := forward(20000); a.len() + b.len() }";
    assert_eq!(pages(direct, 1), 3);
    assert_eq!(pages(forwarded, 2), 3);
}

#[test]
fn forwarded_different_sizes_and_immutable_aliases() {
    let source = "fn make(n: u32) -> List<u32> { List::with_capacity(n) } \
        fn forward(n: u32) -> List<u32> { let size := n; make(size) } \
        fn main() -> u32 { let a := forward(20000); let b := forward(10000); a.len() + b.len() }";
    assert_eq!(pages(source, 2), 2);
}

#[test]
fn recursive_forwarding_terminates() {
    let source = "fn make(n: u32) -> List<u32> { List::with_capacity(n) } \
        fn forward(n: u32) -> List<u32> { if n == 0 { make(n) } else { forward(n) } } \
        fn main() -> u32 { let a := forward(20000); a.len() }";
    assert_eq!(pages(source, 2), 2);
}

#[test]
fn mutable_forwarding_is_not_assumed_constant() {
    let source = "fn make(n: u32) -> List<u32> { List::with_capacity(n) } \
        fn forward(n: u32) -> List<u32> { var size := n; make(size) } \
        fn main() -> u32 { let a := forward(20000); a.len() }";
    assert_eq!(pages(source, 2), 1);
}

#[test]
fn forwarded_call_inspections_are_bounded() {
    use memobits_ir::InstructionKind;
    let source = "fn make(n: u32) -> List<u32> { List::with_capacity(n) } \
        fn forward(n: u32) -> List<u32> { make(n) } \
        fn main() -> u32 { let a := forward(16384); a.len() }";
    let parsed = parse(SourceId(0), source);
    let mut program = lower_module(&parsed.module, "test", &["main".into()]).unwrap();
    let main = &mut program.functions[2];
    let block = &mut main.blocks[0];
    let call = block.instructions.iter().find(|i| matches!(&i.kind,
        InstructionKind::Call { callee, .. } if matches!(callee.source, memobits_ir::Source::Function(FunctionId(1)))))
        .unwrap().clone();
    // The estimator only inspects call sites. Duplicate the site in this
    // synthetic IR to exercise the analysis budget without a huge source.
    block
        .instructions
        .extend(std::iter::repeat(call.clone()).take(4095));
    let exports = BTreeMap::from([("main".into(), FunctionId(2))]);
    let bounded = memobits_wasm::estimate_fixed_heap_pages(&program, &exports).unwrap();
    program.functions[2].blocks[0].instructions.push(call);
    assert_eq!(
        memobits_wasm::estimate_fixed_heap_pages(&program, &exports).unwrap(),
        bounded
    );
}
