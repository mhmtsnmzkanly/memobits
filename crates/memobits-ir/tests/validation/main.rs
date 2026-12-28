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
    assert!(cache.reused(0));
    next = baseline.clone();
    let signature = next.functions[0].signature.clone();
    next.functions[1].values.push(Type::Function(signature));
    next.functions[1].blocks[0].instructions.push(ins(
        Some(1),
        InstructionKind::Constant(Constant::Function(FunctionId(0))),
    ));
    cache.validate(&next).unwrap();
    assert!(cache.reused(0));
    next = baseline.clone();
    next.functions[1].path.name = "renamed".into();
    cache.validate(&next).unwrap();
    assert!(cache.reused(0));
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

#[test]
fn duplicate_path_at_a_reused_slot_keeps_diagnostic_order() {
    use memobits_ir::*;
    let mut p = Program {
        functions: vec![common::function(), common::function()],
        ..Program::default()
    };
    p.functions[1].path.name = "second".into();
    let checked = VerifiedRevision::check(p.clone(), None).unwrap();
    p.functions[0].path = p.functions[1].path.clone();
    p.functions[0].span.start = 100;
    let (_, errors) = VerifiedRevision::check(p.clone(), Some(&checked))
        .err()
        .unwrap();
    assert_eq!(errors, p.validate().unwrap_err());
    assert_eq!(errors[1].function, Some(FunctionId(1)));
}

#[test]
fn direct_and_constant_edges_follow_slots_across_table_edits() {
    use common::*;
    use memobits_ir::*;
    let mut caller = function();
    caller.blocks[0].instructions[0].kind = InstructionKind::Call {
        callee: operand(Source::Function(FunctionId(3)), UseMode::Read),
        arguments: vec![],
    };
    let mut holder = function();
    holder.path.name = "holder".into();
    holder.values.push(Type::Function(holder.signature.clone()));
    holder.blocks[0].instructions.push(ins(
        Some(1),
        InstructionKind::Constant(Constant::Function(FunctionId(3))),
    ));
    let mut unrelated = function();
    unrelated.path.name = "unrelated".into();
    let mut target = function();
    target.path.name = "target".into();
    let baseline = Program {
        functions: vec![caller, holder, unrelated, target],
        ..Program::default()
    };
    let mut cache = VerificationCache::new(&baseline);
    cache.validate(&baseline).unwrap();
    let mut edit = baseline.clone();
    edit.functions[3].path.name = "renamed".into();
    cache.validate(&edit).unwrap();
    assert!(!cache.reused(0));
    assert!(!cache.reused(1));
    assert!(cache.reused(2));
    let mut extra = function();
    extra.path.name = "extra".into();
    let mut extended = baseline.clone();
    extended.functions.push(extra);
    cache.validate(&extended).unwrap();
    assert!((0..4).all(|i| cache.reused(i)));
    assert!(!cache.reused(4));
    let target = &mut edit.functions[3];
    *target.signature.result = bool_ty();
    target.values[0] = bool_ty();
    target.blocks[0].instructions[0].kind = InstructionKind::Constant(Constant::Bool(true));
    assert_eq!(
        cache.validate(&edit).unwrap_err(),
        edit.validate().unwrap_err()
    );
    edit.functions.pop();
    assert_eq!(
        cache.validate(&edit).unwrap_err(),
        edit.validate().unwrap_err()
    );
}

#[test]
fn capture_parameter_mapping_invalidates_closure_and_indirect_call() {
    use common::*;
    use memobits_ir::*;

    let mut lifted = function();
    lifted.path.name = "lifted".into();
    lifted.signature.parameters.push(ParameterType {
        access: Access::Borrow,
        ty: i32_ty(),
    });
    lifted.parameter_locals.push(LocalId(0));
    for name in ["first", "second"] {
        lifted.locals.push(Local {
            name: name.into(),
            ty: Type::Reference {
                access: Access::Borrow,
                inner: Box::new(i32_ty()),
            },
            mutable: false,
            kind: LocalKind::Ordinary,
            span: span(),
        });
    }
    let mut maker = lifted.clone();
    maker.path.name = "maker".into();
    let callable = Type::Function(function().signature);
    maker.values.push(callable.clone());
    maker.blocks[0].instructions.push(ins(
        Some(1),
        InstructionKind::ClosureNew {
            function: FunctionId(2),
            captures: vec![loc(0, UseMode::Borrow)],
        },
    ));
    let mut indirect = function();
    indirect.values.push(callable);
    indirect.blocks[0].instructions = vec![
        ins(
            Some(1),
            InstructionKind::Constant(Constant::Function(FunctionId(3))),
        ),
        ins(
            Some(0),
            InstructionKind::Call {
                callee: val(1, UseMode::Read),
                arguments: vec![],
            },
        ),
    ];
    let mut other = function();
    other.path.name = "other".into();
    let mut p = Program {
        functions: vec![maker, indirect, lifted, other],
        ..Program::default()
    };
    let old = VerifiedRevision::check(p.clone(), None).unwrap();
    p.functions[2].parameter_locals[0] = LocalId(1);
    let next = VerifiedRevision::check(p.clone(), Some(&old)).unwrap();
    assert!(!next.unchanged_inputs(0));
    assert!(!next.reused(1));
    assert!(next.unchanged_inputs(1));
    assert!(next.reused(3));
    p.functions[2].signature.parameters.clear();
    p.functions[2].parameter_locals.clear();
    let (_, errors) = VerifiedRevision::check(p.clone(), Some(&old))
        .err()
        .unwrap();
    assert_eq!(errors, p.validate().unwrap_err());
}

#[test]
fn adding_and_removing_an_address_taken_target_invalidates_the_caller() {
    use common::*;
    use memobits_ir::*;
    let mut target = function();
    target.path.name = "target".into();
    let mut caller = function();
    caller.values.push(Type::Function(target.signature.clone()));
    caller.blocks[0].instructions = vec![
        ins(
            Some(1),
            InstructionKind::Constant(Constant::Function(FunctionId(1))),
        ),
        ins(
            Some(0),
            InstructionKind::Call {
                callee: val(1, UseMode::Read),
                arguments: vec![],
            },
        ),
    ];
    let base = VerifiedRevision::check(
        Program {
            functions: vec![caller, target],
            ..Program::default()
        },
        None,
    )
    .unwrap();
    let mut extended = base.program().clone();
    let mut extra = function();
    extra.path.name = "extra".into();
    extra.values.push(Type::Function(extra.signature.clone()));
    extra.blocks[0].instructions.push(ins(
        Some(1),
        InstructionKind::Constant(Constant::Function(FunctionId(2))),
    ));
    extended.functions.push(extra);
    let added = VerifiedRevision::check(extended, Some(&base)).unwrap();
    let removed = VerifiedRevision::check(base.program().clone(), Some(&added)).unwrap();
    for revision in [&added, &removed] {
        assert!(!revision.reused(0));
        assert!(revision.unchanged_inputs(0));
        assert!(revision.reused(1));
    }
}
