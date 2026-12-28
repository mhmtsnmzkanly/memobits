mod arrays;
mod borrows;
mod cfg;
mod common;
mod enums;
mod structs;

#[test]
fn reuse_requires_a_checked_baseline_and_exact_dependencies() {
    use common::*;
    use memobits_ir::*;
    let mut baseline = Program {
        functions: vec![function(), function()],
        ..Program::default()
    };
    baseline.functions[1].path.name = "other".into();
    let mut next = baseline.clone();
    let mut cache = VerificationCache::new(&baseline);
    cache.validate(&next).unwrap();
    assert!(!cache.reused(0));
    cache.validate(&baseline).unwrap();
    next.functions[1].blocks[0].instructions[0].kind =
        InstructionKind::Constant(Constant::Integer("7".into()));
    cache.validate(&next).unwrap();
    assert!(cache.reused(0));
    assert!(!cache.reused(1));
    next.functions[1].entry = BlockId(2);
    assert_eq!(
        cache.validate(&next).unwrap_err(),
        next.validate().unwrap_err()
    );
    assert!(!cache.reused(0));
    next.functions[1].entry = BlockId(0);
    *next.functions[1].signature.result = bool_ty();
    next.functions[1].values[0] = bool_ty();
    next.functions[1].blocks[0].instructions[0].kind =
        InstructionKind::Constant(Constant::Bool(true));
    cache.validate(&next).unwrap();
    assert!(!cache.reused(0));
    next = baseline.clone();
    let signature = next.functions[0].signature.clone();
    next.functions[1].values.push(Type::Function(signature));
    next.functions[1].blocks[0].instructions.push(ins(
        Some(1),
        InstructionKind::Constant(Constant::Function(FunctionId(0))),
    ));
    cache.validate(&next).unwrap();
    assert!(!cache.reused(0));
    next = baseline.clone();
    next.functions[1].path.name = "renamed".into();
    cache.validate(&next).unwrap();
    assert!(!cache.reused(0));
    next.functions[1].path = next.functions[0].path.clone();
    assert_eq!(
        cache.validate(&next).unwrap_err(),
        next.validate().unwrap_err()
    );
}

#[test]
fn owned_revision_checks_against_its_immediate_predecessor() {
    use memobits_ir::*;
    let first = VerifiedRevision::check(
        Program {
            functions: vec![common::function()],
            ..Program::default()
        },
        None,
    )
    .unwrap();
    assert!(!first.reused(0));
    let mut changed = first.program().clone();
    changed.functions[0].span.end += 1;
    let second = VerifiedRevision::check(changed, Some(&first)).unwrap();
    assert!(!second.reused(0));
    let third = VerifiedRevision::check(second.program().clone(), Some(&second)).unwrap();
    assert!(third.reused(0));
    assert_eq!(third.program(), second.program());
}
