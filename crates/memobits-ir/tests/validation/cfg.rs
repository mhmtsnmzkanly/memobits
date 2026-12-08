use crate::common::*;
use memobits_ir::*;

#[test]
fn accepts_well_formed_function_and_join() {
    let mut f = function();
    f.values.push(bool_ty());
    f.values.push(i32_ty());
    f.blocks[0].instructions.push(Instruction {
        span: Some(span()),
        output: Some(ValueId(1)),
        kind: InstructionKind::Constant(Constant::Bool(true)),
    });
    f.blocks[0].terminator.kind = TerminatorKind::Branch {
        condition: operand(Source::Value(ValueId(1)), UseMode::Read),
        then_edge: Edge {
            target: BlockId(1),
            arguments: vec![operand(Source::Value(ValueId(0)), UseMode::Consume)],
        },
        else_edge: Edge {
            target: BlockId(1),
            arguments: vec![operand(Source::Value(ValueId(0)), UseMode::Consume)],
        },
    };
    f.blocks.push(Block {
        parameters: vec![ValueId(2)],
        instructions: vec![],
        terminator: Terminator {
            span: None,
            kind: TerminatorKind::Return(Some(operand(
                Source::Value(ValueId(2)),
                UseMode::Consume,
            ))),
        },
    });
    assert_eq!(
        Program {
            functions: vec![f],
            ..Program::default()
        }
        .validate(),
        Ok(())
    );
}

#[test]
fn formatted_interpolation_rejects_out_of_range_widths_and_unsupported_fill_bytes() {
    for format in [
        InterpolationFormat {
            width: 0,
            fill: b' ',
            alignment: InterpolationAlignment::Right,
            radix: InterpolationRadix::Decimal,
            prefix: false,
            precision: None,
        },
        InterpolationFormat {
            width: 1025,
            fill: b' ',
            alignment: InterpolationAlignment::Left,
            radix: InterpolationRadix::Decimal,
            prefix: false,
            precision: None,
        },
        InterpolationFormat {
            width: 3,
            fill: b'_',
            alignment: InterpolationAlignment::Center,
            radix: InterpolationRadix::Decimal,
            prefix: false,
            precision: None,
        },
        InterpolationFormat {
            width: 3,
            fill: b' ',
            alignment: InterpolationAlignment::Right,
            radix: InterpolationRadix::Decimal,
            prefix: true,
            precision: None,
        },
        InterpolationFormat {
            width: 3,
            fill: b' ',
            alignment: InterpolationAlignment::Right,
            radix: InterpolationRadix::Decimal,
            prefix: false,
            precision: Some(1025),
        },
    ] {
        let mut f = function();
        f.locals.push(Local {
            name: "formatted".into(),
            ty: Type::String,
            mutable: false,
            kind: LocalKind::Ordinary,
            span: span(),
        });
        f.blocks[0].instructions.push(Instruction {
            span: Some(span()),
            output: None,
            kind: InstructionKind::InitInterpolatedString {
                target: LocalId(0),
                parts: vec![InterpolationPart::FormattedValue(
                    operand(Source::Value(ValueId(0)), UseMode::Read),
                    format,
                )],
            },
        });
        let errors = Program {
            functions: vec![f],
            ..Program::default()
        }
        .validate()
        .unwrap_err();
        assert!(
            errors
                .iter()
                .any(|error| error.message.contains("invalid interpolation width format")),
            "{errors:?}"
        );
    }
}

#[test]
fn rejects_non_scalar_char_constants() {
    for invalid in ["55296", "1114112"] {
        let mut f = function();
        let char_ty = Type::Primitive(Primitive::Char);
        f.signature.result = Box::new(char_ty.clone());
        f.values[0] = char_ty;
        f.blocks[0].instructions[0].kind =
            InstructionKind::Constant(Constant::Integer(invalid.into()));
        let errors = Program {
            functions: vec![f],
            ..Program::default()
        }
        .validate()
        .unwrap_err();
        assert!(
            errors
                .iter()
                .any(|error| error.message.contains("constant")),
            "{invalid}: {errors:?}"
        );
    }
}

#[test]
fn rejects_eager_logical_binary_operations() {
    let mut f = function();
    f.values.extend([bool_ty(), bool_ty()]);
    f.blocks[0].instructions = vec![
        Instruction {
            span: Some(span()),
            output: Some(ValueId(1)),
            kind: InstructionKind::Constant(Constant::Bool(true)),
        },
        Instruction {
            span: Some(span()),
            output: Some(ValueId(2)),
            kind: InstructionKind::Binary {
                op: BinaryOp::And,
                left: operand(Source::Value(ValueId(1)), UseMode::Read),
                right: operand(Source::Value(ValueId(1)), UseMode::Read),
            },
        },
    ];
    f.blocks[0].terminator.kind =
        TerminatorKind::Return(Some(operand(Source::Value(ValueId(0)), UseMode::Consume)));

    let errors = Program {
        functions: vec![f],
        ..Program::default()
    }
    .validate()
    .unwrap_err();
    assert!(errors
        .iter()
        .any(|error| { error.message.contains("short-circuit evaluation") }));
}

#[test]
fn rejects_entry_block_parameters() {
    let mut f = function();
    f.values.push(bool_ty());
    f.blocks[0].parameters.push(ValueId(1));

    let errors = Program {
        functions: vec![f],
        ..Program::default()
    }
    .validate()
    .unwrap_err();
    assert!(errors
        .iter()
        .any(|error| error.message.contains("entry block cannot have parameters")));
}

#[test]
fn reference_types_reject_owned_access_and_reference_results() {
    let mut f = function();
    f.locals.push(Local {
        name: "invalid".into(),
        ty: Type::Reference {
            access: Access::Owned,
            inner: Box::new(i32_ty()),
        },
        mutable: false,
        kind: memobits_ir::LocalKind::Ordinary,
        span: span(),
    });
    f.signature.result = Box::new(Type::Reference {
        access: Access::Borrow,
        inner: Box::new(i32_ty()),
    });

    let errors = Program {
        functions: vec![f],
        ..Program::default()
    }
    .validate()
    .unwrap_err();
    assert!(errors
        .iter()
        .any(|error| error.message.contains("reference cannot use Owned access")));
    assert!(errors.iter().any(|error| {
        error
            .message
            .contains("function result type cannot be a reference")
    }));
}

#[test]
fn calls_require_reference_arguments_for_borrow_and_share_parameters() {
    let mut callee = function();
    callee.path.name = "callee".into();
    callee.signature.parameters = vec![ParameterType {
        access: Access::Borrow,
        ty: i32_ty(),
    }];
    callee.signature.result = Box::new(Type::Primitive(Primitive::Unit));
    callee.parameter_locals = vec![LocalId(0)];
    callee.locals = vec![Local {
        name: "value".into(),
        ty: Type::Reference {
            access: Access::Borrow,
            inner: Box::new(i32_ty()),
        },
        mutable: false,
        kind: memobits_ir::LocalKind::Ordinary,
        span: span(),
    }];
    callee.values.clear();
    callee.blocks[0].instructions.clear();
    callee.blocks[0].terminator.kind = TerminatorKind::Return(None);

    let mut caller = function();
    caller.path.name = "caller".into();
    caller.signature.result = Box::new(Type::Primitive(Primitive::Unit));
    caller.locals = vec![Local {
        name: "shared".into(),
        ty: Type::Reference {
            access: Access::Share,
            inner: Box::new(i32_ty()),
        },
        mutable: true,
        kind: memobits_ir::LocalKind::Ordinary,
        span: span(),
    }];
    caller.values = vec![Type::Primitive(Primitive::Unit)];
    caller.blocks[0].instructions = vec![Instruction {
        span: Some(span()),
        output: Some(ValueId(0)),
        kind: InstructionKind::Call {
            callee: operand(Source::Function(FunctionId(0)), UseMode::Read),
            arguments: vec![operand(Source::Local(LocalId(0)), UseMode::Borrow)],
        },
    }];
    caller.blocks[0].terminator.kind = TerminatorKind::Return(None);

    assert_eq!(
        Program {
            functions: vec![callee.clone(), caller.clone()],
            ..Program::default()
        }
        .validate(),
        Ok(())
    );

    callee.signature.parameters[0].access = Access::Owned;
    callee.locals[0].ty = i32_ty();
    let errors = Program {
        functions: vec![callee, caller],
        ..Program::default()
    }
    .validate()
    .unwrap_err();
    assert!(errors.iter().any(|error| {
        error
            .message
            .contains("call argument type or reference access")
    }));
}

#[test]
fn detects_missing_targets_and_bad_return_type() {
    let mut f = function();
    f.blocks[0].terminator.kind = TerminatorKind::Goto(Edge {
        target: BlockId(9),
        arguments: vec![],
    });
    f.entry = BlockId(8);
    let errors = Program {
        functions: vec![f],
        ..Program::default()
    }
    .validate()
    .unwrap_err();
    assert!(errors.iter().any(|e| e.message.contains("entry block")));
    assert!(errors.iter().any(|e| e.message.contains("edge target")));

    let mut f = function();
    f.values[0] = bool_ty();
    f.blocks[0].instructions[0].kind = InstructionKind::Constant(Constant::Bool(true));
    let errors = Program {
        functions: vec![f],
        ..Program::default()
    }
    .validate()
    .unwrap_err();
    assert!(errors
        .iter()
        .any(|e| e.message.contains("return value type")));
}

#[test]
fn detects_duplicate_values_and_invalid_operand_ids() {
    let mut f = function();
    let duplicate = f.blocks[0].instructions[0].clone();
    f.blocks[0].instructions.push(duplicate);
    f.blocks[0].terminator.kind =
        TerminatorKind::Return(Some(operand(Source::Local(LocalId(4)), UseMode::Consume)));
    let errors = Program {
        functions: vec![f],
        ..Program::default()
    }
    .validate()
    .unwrap_err();
    assert!(errors
        .iter()
        .any(|e| e.message.contains("defined more than once")));
    assert!(errors.iter().any(|e| e.message.contains("out of range")));
}

#[test]
fn checks_call_signature_and_use_modes() {
    let mut caller = function();
    caller.values.push(i32_ty());
    caller.blocks[0].instructions.push(Instruction {
        span: Some(span()),
        output: Some(ValueId(1)),
        kind: InstructionKind::Call {
            callee: operand(Source::Function(FunctionId(1)), UseMode::Read),
            arguments: vec![operand(Source::Value(ValueId(0)), UseMode::Read)],
        },
    });
    let mut callee = function();
    callee.path.name = "take".into();
    callee.signature.parameters.push(ParameterType {
        access: Access::Owned,
        ty: i32_ty(),
    });
    callee.locals.push(Local {
        name: "x".into(),
        ty: i32_ty(),
        mutable: false,
        kind: memobits_ir::LocalKind::Ordinary,
        span: span(),
    });
    callee.parameter_locals.push(LocalId(0));
    let errors = Program {
        functions: vec![caller, callee],
        ..Program::default()
    }
    .validate()
    .unwrap_err();
    assert!(errors.iter().any(|e| e.message.contains("use mode")));
}
