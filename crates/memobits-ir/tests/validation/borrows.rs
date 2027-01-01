use crate::common::*;
use memobits_ir::*;

#[test]
fn validates_reference_parameters_and_loads() {
    let mut f = function();
    f.signature.parameters = vec![ParameterType {
        access: Access::Borrow,
        ty: i32_ty(),
    }];
    f.signature.result = Box::new(Type::Primitive(Primitive::Unit));
    f.parameter_locals = vec![LocalId(0)];
    f.locals = vec![Local {
        name: "value".into(),
        ty: Type::Reference {
            access: Access::Borrow,
            inner: Box::new(i32_ty()),
        },
        mutable: false,
        kind: memobits_ir::LocalKind::Ordinary,
        span: span(),
    }];
    f.values = vec![i32_ty()];
    f.blocks[0].instructions = vec![Instruction {
        span: Some(span()),
        output: Some(ValueId(0)),
        kind: InstructionKind::Load {
            reference: operand(Source::Local(LocalId(0)), UseMode::Borrow),
        },
    }];
    f.blocks[0].terminator.kind = TerminatorKind::Return(None);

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
fn validates_exclusive_reference_stores() {
    let mut f = function();
    f.signature.parameters = vec![ParameterType {
        access: Access::Share,
        ty: i32_ty(),
    }];
    f.signature.result = Box::new(Type::Primitive(Primitive::Unit));
    f.parameter_locals = vec![LocalId(0)];
    f.locals = vec![Local {
        name: "value".into(),
        ty: Type::Reference {
            access: Access::Share,
            inner: Box::new(i32_ty()),
        },
        mutable: false,
        kind: memobits_ir::LocalKind::Ordinary,
        span: span(),
    }];
    f.values = vec![i32_ty()];
    f.blocks[0].instructions = vec![
        Instruction {
            span: Some(span()),
            output: Some(ValueId(0)),
            kind: InstructionKind::Constant(Constant::Integer("9".into())),
        },
        Instruction {
            span: Some(span()),
            output: None,
            kind: InstructionKind::Store {
                reference: operand(Source::Local(LocalId(0)), UseMode::Share),
                value: operand(Source::Value(ValueId(0)), UseMode::Consume),
            },
        },
    ];
    f.blocks[0].terminator.kind = TerminatorKind::Return(None);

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
fn loaded_reference_values_cannot_be_consumed_as_owned() {
    let mut f = function();
    f.signature.parameters = vec![ParameterType {
        access: Access::Borrow,
        ty: i32_ty(),
    }];
    f.parameter_locals = vec![LocalId(0)];
    f.locals = vec![Local {
        name: "value".into(),
        ty: Type::Reference {
            access: Access::Borrow,
            inner: Box::new(i32_ty()),
        },
        mutable: false,
        kind: memobits_ir::LocalKind::Ordinary,
        span: span(),
    }];
    f.values = vec![i32_ty()];
    f.blocks[0].instructions = vec![Instruction {
        span: Some(span()),
        output: Some(ValueId(0)),
        kind: InstructionKind::Load {
            reference: operand(Source::Local(LocalId(0)), UseMode::Borrow),
        },
    }];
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
        .any(|error| error.message.contains("read-only and cannot be consumed")));
}

#[test]
fn read_only_load_provenance_survives_capture_and_block_arguments() {
    let mut f = function();
    f.signature.parameters = vec![ParameterType {
        access: Access::Borrow,
        ty: i32_ty(),
    }];
    f.parameter_locals = vec![LocalId(0)];
    f.locals = vec![Local {
        name: "value".into(),
        ty: Type::Reference {
            access: Access::Borrow,
            inner: Box::new(i32_ty()),
        },
        mutable: false,
        kind: memobits_ir::LocalKind::Ordinary,
        span: span(),
    }];
    f.values = vec![i32_ty(), i32_ty(), i32_ty()];
    f.blocks = vec![
        Block {
            parameters: vec![],
            instructions: vec![
                Instruction {
                    span: Some(span()),
                    output: Some(ValueId(0)),
                    kind: InstructionKind::Load {
                        reference: operand(Source::Local(LocalId(0)), UseMode::Borrow),
                    },
                },
                Instruction {
                    span: Some(span()),
                    output: Some(ValueId(1)),
                    kind: InstructionKind::Capture(operand(
                        Source::Value(ValueId(0)),
                        UseMode::Read,
                    )),
                },
            ],
            terminator: Terminator {
                span: None,
                kind: TerminatorKind::Goto(Edge {
                    target: BlockId(1),
                    arguments: vec![operand(Source::Value(ValueId(1)), UseMode::Read)],
                }),
            },
        },
        Block {
            parameters: vec![ValueId(2)],
            instructions: vec![],
            terminator: Terminator {
                span: None,
                kind: TerminatorKind::Return(Some(operand(
                    Source::Value(ValueId(2)),
                    UseMode::Consume,
                ))),
            },
        },
    ];

    let errors = Program {
        functions: vec![f],
        ..Program::default()
    }
    .validate()
    .unwrap_err();
    assert!(errors
        .iter()
        .any(|error| error.message.contains("read-only and cannot be consumed")));
}

fn copy_function(source_ty: Type, output_ty: Type, mode: UseMode) -> Function {
    let mut f = function();
    f.signature.parameters = vec![ParameterType {
        access: Access::Borrow,
        ty: source_ty.clone(),
    }];
    f.signature.result = Box::new(output_ty.clone());
    f.parameter_locals = vec![LocalId(0)];
    f.locals = vec![Local {
        name: "value".into(),
        ty: Type::Reference {
            access: Access::Borrow,
            inner: Box::new(source_ty),
        },
        mutable: false,
        kind: memobits_ir::LocalKind::Ordinary,
        span: span(),
    }];
    f.values = vec![i32_ty(), output_ty];
    f.blocks[0].instructions = vec![
        Instruction {
            span: Some(span()),
            output: Some(ValueId(0)),
            kind: InstructionKind::Load {
                reference: operand(Source::Local(LocalId(0)), UseMode::Borrow),
            },
        },
        Instruction {
            span: Some(span()),
            output: Some(ValueId(1)),
            kind: InstructionKind::Copy {
                source: operand(Source::Value(ValueId(0)), mode),
            },
        },
    ];
    f.blocks[0].terminator.kind =
        TerminatorKind::Return(Some(operand(Source::Value(ValueId(1)), UseMode::Consume)));
    f
}

#[test]
fn consuming_a_loaded_scalar_capture_is_rejected_even_when_unused() {
    let mut f = copy_function(i32_ty(), i32_ty(), UseMode::Read);
    f.blocks[0].instructions[1].kind = InstructionKind::Capture(val(0, UseMode::Consume));
    // Return an unrelated constant so the only escape is the capture itself.
    f.values.push(i32_ty());
    f.blocks[0].instructions.push(Instruction {
        span: Some(span()),
        output: Some(ValueId(2)),
        kind: InstructionKind::Constant(Constant::Integer("42".into())),
    });
    f.blocks[0].terminator.kind = TerminatorKind::Return(Some(val(2, UseMode::Consume)));
    // Exercise both the suffix scan and the indexed path. Later unrelated
    // definitions must not suppress or reorder the invalid capture.
    let validate = |function| {
        Program {
            functions: vec![function],
            ..Program::default()
        }
        .validate()
        .unwrap_err()
    };
    let errors = validate(f.clone());
    assert_eq!(errors.len(), 1);
    assert!(errors[0]
        .message
        .contains("read-only and cannot be consumed"));
    for id in 3..100 {
        f.values.push(i32_ty());
        f.blocks[0].instructions.push(Instruction {
            span: Some(span()),
            output: Some(ValueId(id)),
            kind: InstructionKind::Constant(Constant::Integer("0".into())),
        });
    }
    assert_eq!(validate(f), errors);
}

#[test]
fn copy_turns_a_loaded_read_only_value_into_an_owned_value() {
    let f = copy_function(i32_ty(), i32_ty(), UseMode::Read);
    Program {
        functions: vec![f],
        ..Program::default()
    }
    .validate()
    .unwrap();
}

#[test]
fn copy_requires_a_primitive_read_source_with_matching_output() {
    let messages = |f: Function| -> Vec<String> {
        Program {
            functions: vec![f],
            ..Program::default()
        }
        .validate()
        .unwrap_err()
        .into_iter()
        .map(|error| error.message)
        .collect()
    };
    assert!(
        messages(copy_function(i32_ty(), i32_ty(), UseMode::Consume))
            .iter()
            .any(|m| m.contains("only read its source"))
    );
    let mut f = copy_function(i32_ty(), bool_ty(), UseMode::Read);
    f.values[0] = i32_ty();
    assert!(messages(f)
        .iter()
        .any(|m| m.contains("copy output type differs")));
    let mut f = copy_function(i32_ty(), i32_ty(), UseMode::Read);
    f.values[0] = Type::Array {
        element: Box::new(i32_ty()),
        len: 2,
    };
    f.values[1] = f.values[0].clone();
    assert!(messages(f)
        .iter()
        .any(|m| m.contains("copy is available only for primitive values")));
}

#[test]
fn validation_resets_definition_and_read_only_flags_between_functions() {
    let borrowed = copy_function(i32_ty(), i32_ty(), UseMode::Read);
    let mut owned = borrowed.clone();
    owned.path.name = "owned".into();
    // Both functions define IDs 0 and 1. Only the first loads ID 0
    // through a reference. The second can return ID 0 directly.
    owned.blocks[0].instructions[0].kind =
        InstructionKind::Constant(Constant::Integer("42".into()));
    owned.blocks[0].terminator.kind = TerminatorKind::Return(Some(val(0, UseMode::Consume)));

    Program {
        functions: vec![borrowed, owned],
        ..Program::default()
    }
    .validate()
    .unwrap();
}

// ---- user-defined struct types ----
