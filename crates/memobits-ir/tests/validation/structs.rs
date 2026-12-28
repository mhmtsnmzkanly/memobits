use crate::common::*;
use memobits_ir::*;

pub fn struct_def(name: &str, fields: Vec<(&str, Type)>) -> TypeDef {
    TypeDef {
        path: CanonicalType {
            package: "test".into(),
            module: vec!["main".into()],
            name: name.into(),
        },
        span: span(),
        error_ancestry: None,
        entry_outcome: None,
        kind: TypeDefKind::Struct {
            fields: fields
                .into_iter()
                .map(|(name, ty)| FieldDef {
                    name: name.into(),
                    public: false,
                    ty,
                })
                .collect(),
        },
    }
}

/// `type P { x: i32, y: i32 }` and a function building one, binding it to the
/// local `p`, then reading field `y` through a field address and a load.
fn struct_program() -> Program {
    let mut f = function();
    f.signature.result = Box::new(Type::Primitive(Primitive::Unit));
    f.locals = vec![Local {
        name: "p".into(),
        ty: Type::Struct(TypeId(0)),
        mutable: false,
        kind: memobits_ir::LocalKind::Ordinary,
        span: span(),
    }];
    f.values = vec![
        i32_ty(),
        i32_ty(),
        Type::Struct(TypeId(0)),
        Type::Reference {
            access: Access::Borrow,
            inner: Box::new(i32_ty()),
        },
        i32_ty(),
    ];
    f.blocks[0].instructions = vec![
        ins(
            Some(0),
            InstructionKind::Constant(Constant::Integer("1".into())),
        ),
        ins(
            Some(1),
            InstructionKind::Constant(Constant::Integer("2".into())),
        ),
        ins(
            Some(2),
            InstructionKind::StructNew {
                ty: TypeId(0),
                fields: vec![val(0, UseMode::Consume), val(1, UseMode::Consume)],
            },
        ),
        ins(
            None,
            InstructionKind::Assign {
                target: LocalId(0),
                value: val(2, UseMode::Consume),
                initialize: true,
            },
        ),
        ins(
            Some(3),
            InstructionKind::FieldAddr {
                loan: LoanId(0),
                base: loc(0, UseMode::Borrow),
                field: 1,
                access: Access::Borrow,
            },
        ),
        ins(
            Some(4),
            InstructionKind::Load {
                reference: val(3, UseMode::Borrow),
            },
        ),
    ];
    f.blocks[0].terminator.kind = TerminatorKind::Return(None);
    Program {
        functions: vec![f],
        types: vec![struct_def("P", vec![("x", i32_ty()), ("y", i32_ty())])],
    }
}
fn struct_errors(edit: impl FnOnce(&mut Program)) -> Vec<String> {
    let mut program = struct_program();
    edit(&mut program);
    program
        .validate()
        .unwrap_err()
        .into_iter()
        .map(|e| e.message)
        .collect()
}

#[test]
fn accepts_struct_creation_field_address_and_load() {
    assert_eq!(struct_program().validate(), Ok(()));
}

#[test]
fn rejects_out_of_range_struct_type_ids() {
    let errors = struct_errors(|p| {
        p.functions[0].locals[0].ty = Type::Struct(TypeId(7));
    });
    assert!(has(&errors, "out of range"), "{errors:?}");
    let errors = struct_errors(|p| {
        p.functions[0].blocks[0].instructions[2].kind = InstructionKind::StructNew {
            ty: TypeId(7),
            fields: vec![val(0, UseMode::Consume), val(1, UseMode::Consume)],
        };
    });
    assert!(has(&errors, "out of range"), "{errors:?}");
}

#[test]
fn rejects_invalid_struct_creation() {
    let errors = struct_errors(|p| {
        p.functions[0].blocks[0].instructions[2].kind = InstructionKind::StructNew {
            ty: TypeId(0),
            fields: vec![val(0, UseMode::Consume)],
        };
    });
    assert!(has(&errors, "operand count"), "{errors:?}");
    let errors = struct_errors(|p| {
        p.functions[0].values[1] = Type::Primitive(Primitive::Bool);
        p.functions[0].blocks[0].instructions[1].kind =
            InstructionKind::Constant(Constant::Bool(true));
    });
    assert!(
        has(&errors, "differs from the declared field type"),
        "{errors:?}"
    );
    let errors = struct_errors(|p| {
        if let InstructionKind::StructNew { fields, .. } =
            &mut p.functions[0].blocks[0].instructions[2].kind
        {
            fields[0].mode = UseMode::Read;
        }
    });
    assert!(has(&errors, "must be consumed"), "{errors:?}");
    let errors = struct_errors(|p| {
        p.functions[0].values[2] = i32_ty();
    });
    assert!(has(&errors, "created struct type"), "{errors:?}");
}

#[test]
fn rejects_invalid_field_addresses() {
    let errors = struct_errors(|p| {
        if let InstructionKind::FieldAddr { field, .. } =
            &mut p.functions[0].blocks[0].instructions[4].kind
        {
            *field = 2;
        }
    });
    assert!(has(&errors, "field index 2 is out of range"), "{errors:?}");
    let errors = struct_errors(|p| {
        p.functions[0].values[3] = Type::Reference {
            access: Access::Borrow,
            inner: Box::new(Type::Primitive(Primitive::Bool)),
        };
    });
    assert!(has(&errors, "output type is incompatible"), "{errors:?}");
    let errors = struct_errors(|p| {
        if let InstructionKind::FieldAddr { base, .. } =
            &mut p.functions[0].blocks[0].instructions[4].kind
        {
            base.mode = UseMode::Share;
        }
    });
    assert!(has(&errors, "base mode"), "{errors:?}");
    let errors = struct_errors(|p| {
        if let InstructionKind::FieldAddr { base, .. } =
            &mut p.functions[0].blocks[0].instructions[4].kind
        {
            *base = val(0, UseMode::Borrow);
        }
    });
    assert!(has(&errors, "must be a struct owner"), "{errors:?}");
    let errors = struct_errors(|p| {
        if let InstructionKind::FieldAddr { loan, .. } =
            &mut p.functions[0].blocks[0].instructions[4].kind
        {
            *loan = LoanId(0);
        }
        // A second field address reusing loan 0.
        let duplicate = p.functions[0].blocks[0].instructions[4].clone();
        p.functions[0].values.push(Type::Reference {
            access: Access::Borrow,
            inner: Box::new(i32_ty()),
        });
        let mut duplicate = duplicate;
        duplicate.output = Some(ValueId(5));
        p.functions[0].blocks[0].instructions.push(duplicate);
    });
    assert!(
        has(&errors, "loan ID is defined more than once"),
        "{errors:?}"
    );
}

#[test]
fn rejects_unsupported_struct_shapes() {
    // A whole-struct load is never valid, and a reference never refers to a reference.
    let errors = struct_errors(|p| {
        let f = &mut p.functions[0];
        f.values[3] = Type::Reference {
            access: Access::Borrow,
            inner: Box::new(Type::Struct(TypeId(0))),
        };
    });
    assert!(has(&errors, "output type is incompatible"), "{errors:?}");
    let errors = struct_errors(|p| {
        let f = &mut p.functions[0];
        f.values[3] = Type::Reference {
            access: Access::Borrow,
            inner: Box::new(Type::Reference {
                access: Access::Borrow,
                inner: Box::new(Type::Struct(TypeId(0))),
            }),
        };
    });
    assert!(has(&errors, "must refer to"), "{errors:?}");
}

#[test]
fn accepts_struct_signatures_references_and_block_parameters() {
    let struct_ty = Type::Struct(TypeId(0));
    let mut program = struct_program();
    {
        let f = &mut program.functions[0];
        // fn f(a: P, b: borrow P, c: share P) -> P
        for (access, local_ty) in [
            (Access::Owned, struct_ty.clone()),
            (
                Access::Borrow,
                Type::Reference {
                    access: Access::Borrow,
                    inner: Box::new(struct_ty.clone()),
                },
            ),
            (
                Access::Share,
                Type::Reference {
                    access: Access::Share,
                    inner: Box::new(struct_ty.clone()),
                },
            ),
        ] {
            f.signature.parameters.push(ParameterType {
                access,
                ty: struct_ty.clone(),
            });
            f.locals.push(Local {
                name: "q".into(),
                ty: local_ty,
                mutable: false,
                kind: memobits_ir::LocalKind::Ordinary,
                span: span(),
            });
            f.parameter_locals.push(LocalId(f.locals.len() as u32 - 1));
        }
        *f.signature.result = struct_ty.clone();
        f.blocks[0].terminator.kind = TerminatorKind::Unreachable;
        // A struct-typed block parameter.
        f.values.push(struct_ty.clone());
        f.blocks.push(Block {
            parameters: vec![ValueId(5)],
            instructions: vec![],
            terminator: Terminator {
                span: None,
                kind: TerminatorKind::Unreachable,
            },
        });
        // A field address through a share reference parameter, at Share access.
        f.values.push(Type::Reference {
            access: Access::Share,
            inner: Box::new(i32_ty()),
        });
        f.blocks[0].instructions.push(ins(
            Some(6),
            InstructionKind::FieldAddr {
                loan: LoanId(1),
                base: loc(3, UseMode::Share),
                field: 0,
                access: Access::Share,
            },
        ));
    }
    assert_eq!(program.validate(), Ok(()));
    // A borrow reference cannot be strengthened into a share field address.
    let mut weaker = program.clone();
    if let InstructionKind::FieldAddr { base, .. } =
        &mut weaker.functions[0].blocks[0].instructions[6].kind
    {
        *base = loc(2, UseMode::Share);
    }
    let errors: Vec<_> = weaker
        .validate()
        .unwrap_err()
        .into_iter()
        .map(|e| e.message)
        .collect();
    assert!(
        has(&errors, "cannot strengthen reference access"),
        "{errors:?}"
    );
}

#[test]
fn rejects_invalid_struct_definitions() {
    // A struct that contains itself by value has no finite size, directly,
    // through an array, or through another struct.
    let errors = struct_errors(|p| {
        p.types
            .push(struct_def("Node", vec![("next", Type::Struct(TypeId(1)))]));
    });
    assert!(has(&errors, "contains itself by value"), "{errors:?}");
    let errors = struct_errors(|p| {
        p.types.push(struct_def(
            "Node",
            vec![(
                "kids",
                Type::Array {
                    element: Box::new(Type::Struct(TypeId(1))),
                    len: 2,
                },
            )],
        ));
    });
    assert!(has(&errors, "contains itself by value"), "{errors:?}");
    let errors = struct_errors(|p| {
        p.types
            .push(struct_def("A", vec![("b", Type::Struct(TypeId(2)))]));
        p.types
            .push(struct_def("B", vec![("a", Type::Struct(TypeId(1)))]));
    });
    assert!(has(&errors, "contains itself by value"), "{errors:?}");
    // Nested struct and array fields are valid, at any depth.
    let mut program = struct_program();
    {
        let p = &mut program;
        p.types
            .push(struct_def("Outer", vec![("p", Type::Struct(TypeId(0)))]));
        p.types.push(struct_def(
            "Grid",
            vec![(
                "cells",
                Type::Array {
                    element: Box::new(Type::Array {
                        element: Box::new(Type::Struct(TypeId(1))),
                        len: 2,
                    }),
                    len: 2,
                },
            )],
        ));
    }
    assert_eq!(program.validate(), Ok(()));
    // A reference or Unit-array field is not a value type.
    let errors = struct_errors(|p| {
        p.types[0] = struct_def(
            "P",
            vec![(
                "y",
                Type::Array {
                    element: Box::new(Type::Primitive(Primitive::Unit)),
                    len: 2,
                },
            )],
        );
    });
    assert!(has(&errors, "must be a non-Unit primitive"), "{errors:?}");
    let errors = struct_errors(|p| {
        p.types[0] = struct_def("P", vec![("x", i32_ty()), ("x", i32_ty())]);
    });
    assert!(has(&errors, "more than once"), "{errors:?}");
    let errors = struct_errors(|p| {
        p.types.push(p.types[0].clone());
    });
    assert!(has(&errors, "duplicate canonical type path"), "{errors:?}");
    let errors = struct_errors(|p| {
        p.types[0].path.name = String::new();
    });
    assert!(has(&errors, "invalid canonical type path"), "{errors:?}");
    let errors = struct_errors(|p| {
        p.types[0] = struct_def("P", vec![("x", Type::Primitive(Primitive::Unit))]);
    });
    assert!(has(&errors, "must be a non-Unit primitive"), "{errors:?}");
}

#[test]
fn nominal_struct_types_with_equal_fields_are_distinct() {
    // Assigning a `Q` value to a local of type `P` is a type mismatch.
    let errors = struct_errors(|p| {
        p.types
            .push(struct_def("Q", vec![("x", i32_ty()), ("y", i32_ty())]));
        p.functions[0].values[2] = Type::Struct(TypeId(1));
        p.functions[0].blocks[0].instructions[2].kind = InstructionKind::StructNew {
            ty: TypeId(1),
            fields: vec![val(0, UseMode::Consume), val(1, UseMode::Consume)],
        };
    });
    assert!(
        has(&errors, "assignment value type differs from local type"),
        "{errors:?}"
    );
}

fn extract_program(edit: impl FnOnce(&mut Program)) -> Program {
    let mut program = struct_program();
    // Replace the field address and load by one extraction of field `y`.
    program.functions[0].values[3] = i32_ty();
    program.functions[0].values.truncate(4);
    program.functions[0].blocks[0].instructions.truncate(4);
    program.functions[0].blocks[0].instructions.push(ins(
        Some(3),
        InstructionKind::Extract {
            base: loc(0, UseMode::Consume),
            field: 1,
        },
    ));
    edit(&mut program);
    program
}

fn extract_errors(edit: impl FnOnce(&mut Program)) -> Vec<String> {
    extract_program(edit)
        .validate()
        .unwrap_err()
        .into_iter()
        .map(|e| e.message)
        .collect()
}

#[test]
fn accepts_field_extraction_of_a_primitive_with_read_or_consume() {
    assert_eq!(extract_program(|_| {}).validate(), Ok(()));
    assert_eq!(
        extract_program(|p| {
            if let InstructionKind::Extract { base, .. } =
                &mut p.functions[0].blocks[0].instructions[4].kind
            {
                base.mode = UseMode::Read;
            }
        })
        .validate(),
        Ok(())
    );
}

#[test]
fn rejects_invalid_field_extractions() {
    let errors = extract_errors(|p| {
        if let InstructionKind::Extract { field, .. } =
            &mut p.functions[0].blocks[0].instructions[4].kind
        {
            *field = 2;
        }
    });
    assert!(has(&errors, "field index 2 is out of range"), "{errors:?}");
    let errors = extract_errors(|p| {
        p.functions[0].values[3] = Type::Primitive(Primitive::Bool);
    });
    assert!(has(&errors, "differs from the field type"), "{errors:?}");
    let errors = extract_errors(|p| {
        if let InstructionKind::Extract { base, .. } =
            &mut p.functions[0].blocks[0].instructions[4].kind
        {
            base.mode = UseMode::Borrow;
        }
    });
    assert!(has(&errors, "read or consumed"), "{errors:?}");
    let errors = extract_errors(|p| {
        p.functions[0].blocks[0].instructions[4].output = None;
    });
    assert!(has(&errors, "requires an output"), "{errors:?}");
}

#[test]
fn an_aggregate_extraction_must_be_followed_by_a_consuming_use() {
    // Field `y` becomes a nested struct, so reading it out without consuming
    // the whole value would be a partial move.
    let nested = |p: &mut Program, mode: UseMode| {
        p.types[0] = struct_def("P", vec![("x", i32_ty()), ("y", Type::Struct(TypeId(1)))]);
        p.types.push(struct_def("Q", vec![("a", i32_ty())]));
        p.functions[0].values[3] = Type::Struct(TypeId(1));
        if let InstructionKind::Extract { base, .. } =
            &mut p.functions[0].blocks[0].instructions[4].kind
        {
            base.mode = mode;
        }
    };
    let errors = extract_errors(|p| nested(p, UseMode::Read));
    assert!(
        has(&errors, "consuming use of the whole value"),
        "{errors:?}"
    );
    let errors = extract_errors(|p| nested(p, UseMode::Consume));
    assert!(
        !has(&errors, "consuming use of the whole value"),
        "{errors:?}"
    );
}

// ---- user-defined enum types ----

#[test]
fn staged_owner_can_replace_only_a_mutable_owned_parameter() {
    let mut f = function();
    let ty = Type::Struct(TypeId(0));
    for name in ["target", "source"] {
        f.parameter_locals.push(LocalId(f.locals.len() as u32));
        f.signature.parameters.push(ParameterType {
            access: Access::Owned,
            ty: ty.clone(),
        });
        f.locals.push(Local {
            name: name.into(),
            ty: ty.clone(),
            mutable: name == "target",
            kind: LocalKind::Ordinary,
            span: span(),
        });
    }
    for kind in [
        InstructionKind::Assign {
            target: LocalId(0),
            value: loc(1, UseMode::Consume),
            initialize: false,
        },
        InstructionKind::EndStructLocal { local: LocalId(1) },
        InstructionKind::EndStructLocal { local: LocalId(0) },
    ] {
        f.blocks[0].instructions.push(ins(None, kind));
    }
    let mut program = Program {
        functions: vec![f],
        types: vec![struct_def("Note", vec![("text", Type::String)])],
    };
    program.validate().unwrap();
    program.functions[0].locals[0].mutable = false;
    assert!(program.validate().is_err());
    program.functions[0].locals[0].mutable = true;
    if let InstructionKind::Assign { initialize, .. } =
        &mut program.functions[0].blocks[0].instructions[1].kind
    {
        *initialize = true;
    }
    assert!(program.validate().is_err());
}

#[test]
fn incremental_type_changes_follow_nested_dependencies_and_report_bad_fields() {
    let mut old = struct_program();
    old.types.push(struct_def(
        "Wrapper",
        vec![("item", Type::Struct(TypeId(0)))],
    ));
    old.types
        .push(struct_def("Separate", vec![("flag", bool_ty())]));
    for (name, ty) in [("nested", 1), ("unrelated", 2)] {
        let mut user = function();
        user.path.name = name.into();
        user.locals.push(Local {
            name: "items".into(),
            ty: Type::List(Box::new(Type::Struct(TypeId(ty)))),
            mutable: false,
            kind: LocalKind::Ordinary,
            span: span(),
        });
        old.functions.push(user);
    }
    let mut cache = VerificationCache::new(&old);
    cache.validate(&old).unwrap();
    let mut next = old.clone();
    next.types[0].path.name = "Point".into();
    cache.validate(&next).unwrap();
    assert!(!cache.reused(0));
    assert!(!cache.reused(1));
    assert!(cache.reused(2));

    next.types[0] = struct_def("Point", vec![("x", i32_ty())]);
    assert_eq!(
        cache.validate(&next).unwrap_err(),
        next.validate().unwrap_err()
    );
    assert!(!cache.reused(2));
    next = old.clone();
    next.types.pop();
    assert_eq!(
        cache.validate(&next).unwrap_err(),
        next.validate().unwrap_err()
    );
}

#[test]
fn appended_definition_can_change_nested_function_type_validation() {
    // Structural checks accept a function array without resolving every
    // nested nominal ID. An appended definition can change borrow discovery.
    let mut user = function();
    let mut callback = user.signature.clone();
    callback.parameters.push(ParameterType {
        access: Access::Owned,
        ty: Type::Enum(TypeId(0)),
    });
    user.locals.push(Local {
        name: "callbacks".into(),
        ty: Type::Array {
            element: Box::new(Type::Function(callback)),
            len: 1,
        },
        mutable: false,
        kind: LocalKind::Ordinary,
        span: span(),
    });
    let old = Program {
        functions: vec![user],
        types: vec![],
    };
    let mut cache = VerificationCache::new(&old);
    cache.validate(&old).unwrap();
    let mut next = old.clone();
    let mut option = struct_def("(borrow i32)?", vec![]);
    option.kind = TypeDefKind::Enum {
        variants: vec![
            VariantDef {
                name: "Some".into(),
                payload: vec![Type::Reference {
                    access: Access::Borrow,
                    inner: Box::new(i32_ty()),
                }],
            },
            VariantDef {
                name: "None".into(),
                payload: vec![],
            },
        ],
    };
    next.types.push(option);
    let errors = next.validate().unwrap_err();
    assert!(errors.iter().any(|e| e.message.contains("borrow Option")));
    assert_eq!(cache.validate(&next).unwrap_err(), errors);
}

#[test]
fn derived_error_users_follow_ancestor_edits_and_cycles() {
    let mut types = ["Error", "Parent", "Leaf"]
        .map(|name| struct_def(name, vec![("code", Type::Primitive(Primitive::U32))]));
    types[0].path.module = vec!["__prelude".into()];
    types[0].error_ancestry = Some(ErrorAncestry::Root);
    types[1].error_ancestry = Some(ErrorAncestry::Derived(TypeId(0)));
    types[2].error_ancestry = Some(ErrorAncestry::Derived(TypeId(1)));
    let mut user = function();
    user.locals.push(Local {
        name: "error".into(),
        ty: Type::Struct(TypeId(2)),
        mutable: false,
        kind: LocalKind::Ordinary,
        span: span(),
    });
    let mut program = Program {
        types: types.into(),
        functions: vec![user],
    };
    let before = VerifiedRevision::check(program.clone(), None).unwrap();
    program.types[1].path.name = "Renamed".into();
    let renamed = VerifiedRevision::check(program.clone(), Some(&before)).unwrap();
    assert!(!renamed.unchanged_inputs(0));
    program.types[1].error_ancestry = Some(ErrorAncestry::Derived(TypeId(2)));
    let expected = program.validate().unwrap_err();
    assert!(expected
        .iter()
        .any(|e| e.message.contains("no valid Error ancestor")));
    let (_, errors) = VerifiedRevision::check(program, Some(&renamed))
        .err()
        .unwrap();
    assert_eq!(errors, expected);
    VerifiedRevision::check(before.program().clone(), Some(&renamed)).unwrap();
}
