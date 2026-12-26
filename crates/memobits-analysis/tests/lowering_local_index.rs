use memobits_analysis::lower_module;
use memobits_diagnostics::SourceId;
use memobits_ir::Source;
use memobits_syntax::parse;

#[test]
fn nested_shadowed_bindings_keep_distinct_local_ids() {
    let parsed = parse(
        SourceId(91),
        "fn first(x: i32) -> i32 { let y := { let x := 2; x }; x + y }
         fn second(x: i32) -> i32 { let x := 3; x }",
    );
    assert!(parsed.diagnostics.is_empty());
    let program = lower_module(&parsed.module, "test", &["main".into()]).unwrap();
    program.validate().unwrap();
    assert_eq!(program.functions[0].locals.len(), 3);
    assert_eq!(program.functions[1].locals.len(), 2);
    let first = &program.functions[0];
    let mut reads = Vec::new();
    for instruction in first.blocks.iter().flat_map(|block| &block.instructions) {
        instruction.kind.for_each_operand(|operand| {
            if let Source::Local(id) = operand.source {
                reads.push(id.0 as usize);
            }
        });
    }
    let shadowed: Vec<_> = first
        .locals
        .iter()
        .enumerate()
        .filter(|(_, local)| local.name == "x")
        .map(|(index, _)| index)
        .collect();
    assert_eq!(shadowed.len(), 2);
    assert!(shadowed.iter().all(|index| reads.contains(index)));
    assert!(memobits_ownership::check_moves(&program).is_empty());
}
