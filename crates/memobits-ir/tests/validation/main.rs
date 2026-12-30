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
    // Moving the caller preserves local inputs but must not mask a
    // different indirect target set in either direction.
    for shift in [0, 100] {
        let mut candidate = extended.clone();
        let mut moved = candidate.functions[0].span;
        moved.start += shift;
        moved.end += shift;
        candidate.functions[0]
            .try_relocate(moved, |_| None)
            .unwrap();
        let added = VerifiedRevision::check(candidate.clone(), Some(&base)).unwrap();
        assert_eq!(added.program(), &candidate);
        let removed = VerifiedRevision::check(base.program().clone(), Some(&added)).unwrap();
        for revision in [&added, &removed] {
            assert!(!revision.reused(0));
            assert!(revision.unchanged_inputs(0));
            assert!(revision.reused(1));
        }
    }
}

#[test]
fn revision_reuses_only_uniform_moves_with_matching_operands_and_constants() {
    use common::*;
    use memobits_diagnostics::{SourceId, Span};
    use memobits_ir::*;

    fn returned(program: &mut Program) -> &mut Span {
        let TerminatorKind::Return(Some(value)) =
            &mut program.functions[0].blocks[0].terminator.kind
        else {
            unreachable!()
        };
        value.span.as_mut().unwrap()
    }

    let mut original = Program {
        functions: vec![function()],
        ..Program::default()
    };
    original.functions[0].span.end = 10;
    *returned(&mut original) = Span {
        start: 4,
        end: 6,
        ..span()
    };
    let base = VerifiedRevision::check(original.clone(), None).unwrap();
    let mut moved = original.clone();
    moved.functions[0]
        .try_relocate(
            Span {
                start: 20,
                end: 30,
                ..span()
            },
            |_| None,
        )
        .unwrap();
    assert_eq!(returned(&mut moved).start, 24);
    let shifted = VerifiedRevision::check(moved.clone(), Some(&base)).unwrap();
    assert!(shifted.reused(0));
    assert_eq!(shifted.program(), &moved);
    let back = VerifiedRevision::check(original.clone(), Some(&shifted)).unwrap();
    assert!(back.reused(0));

    let miss = |input: Program| {
        let checked = VerifiedRevision::check(input.clone(), Some(&base)).unwrap();
        assert!(!checked.reused(0));
        assert_eq!(checked.program(), &input);
    };
    let mut changed = moved.clone();
    changed.functions[0].blocks[0].instructions[0].kind =
        InstructionKind::Constant(Constant::Integer("43".into()));
    miss(changed);
    let valid = *returned(&mut moved);
    for operand in [
        Span {
            source: SourceId(1),
            ..valid
        },
        Span { start: 25, ..valid },
        Span { end: 31, ..valid },
        Span { end: 24, ..valid },
    ] {
        *returned(&mut moved) = operand;
        miss(moved.clone());
    }

    *returned(&mut moved) = Span { end: 23, ..valid };
    let (raw, errors) = VerifiedRevision::check(moved.clone(), Some(&base))
        .err()
        .unwrap();
    assert_eq!(raw, moved);
    assert_eq!(errors, moved.validate().unwrap_err());
    assert_eq!(base.program(), &original);
}

#[test]
fn moved_caller_still_checks_the_callee_signature() {
    use common::*;
    use memobits_diagnostics::Span;
    use memobits_ir::*;

    let mut caller = function();
    caller.blocks[0].instructions[0].kind = InstructionKind::Call {
        callee: operand(Source::Function(FunctionId(1)), UseMode::Read),
        arguments: vec![],
    };
    let mut target = function();
    target.path.name = "target".into();
    let mut program = Program {
        functions: vec![caller, target],
        ..Program::default()
    };
    let base = VerifiedRevision::check(program.clone(), None).unwrap();
    program.functions[0]
        .try_relocate(
            Span {
                start: 10,
                end: 11,
                ..span()
            },
            |_| None,
        )
        .unwrap();
    let moved = VerifiedRevision::check(program.clone(), Some(&base)).unwrap();
    assert!(moved.reused(0));

    let target = &mut program.functions[1];
    *target.signature.result = bool_ty();
    target.values[0] = bool_ty();
    target.blocks[0].instructions[0].kind = InstructionKind::Constant(Constant::Bool(true));
    let (raw, errors) = VerifiedRevision::check(program.clone(), Some(&base))
        .err()
        .unwrap();
    assert_eq!(raw, program);
    assert_eq!(errors, program.validate().unwrap_err());
}

#[test]
fn global_paths_and_local_errors_keep_source_order_across_batches() {
    use common::*;
    use memobits_ir::*;
    let mut p = Program::default();
    for i in 0..515 {
        let mut f = function();
        f.path.name = format!("f{i}");
        for value in 1..4 {
            f.values.push(i32_ty());
            f.blocks[0].instructions.push(ins(
                Some(value),
                InstructionKind::Constant(Constant::Integer("7".into())),
            ));
        }
        p.functions.push(f);
    }
    p.functions[1].entry = BlockId(1);
    p.functions[257].path.name = "f1".into();
    p.functions[257].span.start = 3;
    p.functions[514].entry = BlockId(1);
    let errors = p.validate().unwrap_err();
    assert_eq!(
        errors
            .iter()
            .map(|e| (e.function.unwrap().0, e.message.as_str()))
            .collect::<Vec<_>>(),
        [
            (1, "entry block does not exist"),
            (257, "reversed function span"),
            (257, "duplicate canonical function path"),
            (514, "entry block does not exist"),
        ]
    );
}
