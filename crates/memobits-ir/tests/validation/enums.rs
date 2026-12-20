use crate::common::*;
use memobits_ir::*;

use crate::structs::struct_def;

fn enum_def(name: &str, variants: Vec<(&str, Vec<Type>)>) -> TypeDef {
    TypeDef {
        path: CanonicalType {
            package: "test".into(),
            module: vec!["main".into()],
            name: name.into(),
        },
        span: span(),
        error_ancestry: None,
        entry_outcome: None,
        kind: TypeDefKind::Enum {
            variants: variants
                .into_iter()
                .map(|(name, payload)| VariantDef {
                    name: name.into(),
                    payload,
                })
                .collect(),
        },
    }
}

#[test]
fn compiler_known_option_requires_some_and_none_shape() {
    let mut option = enum_def("i32?", vec![("Some", vec![i32_ty()]), ("None", vec![])]);
    option.entry_outcome = Some(EntryOutcome::Option);
    let mut program = Program {
        types: vec![option],
        ..Program::default()
    };
    assert_eq!(program.validate(), Ok(()));
    let TypeDefKind::Enum { variants } = &mut program.types[0].kind else {
        unreachable!()
    };
    variants[1].payload.push(i32_ty());
    assert!(program.validate().unwrap_err().iter().any(|error| {
        error
            .message
            .contains("invalid compiler-known entry outcome shape")
    }));
}

/// `type E [ A, B(i32), C(i32, Bool) ]` (type 0) and a function binding
/// `E::B(1)` to the local `e`.
fn enum_program() -> Program {
    let mut f = function();
    f.signature.result = Box::new(Type::Primitive(Primitive::Unit));
    f.locals = vec![Local {
        name: "e".into(),
        ty: Type::Enum(TypeId(0)),
        mutable: false,
        kind: memobits_ir::LocalKind::Ordinary,
        span: span(),
    }];
    f.values = vec![i32_ty(), Type::Enum(TypeId(0))];
    f.blocks[0].instructions = vec![
        ins(
            Some(0),
            InstructionKind::Constant(Constant::Integer("1".into())),
        ),
        ins(
            Some(1),
            InstructionKind::EnumNew {
                ty: TypeId(0),
                variant: 1,
                payload: vec![val(0, UseMode::Consume)],
            },
        ),
        ins(
            None,
            InstructionKind::Assign {
                target: LocalId(0),
                value: val(1, UseMode::Consume),
                initialize: true,
            },
        ),
    ];
    f.blocks[0].terminator.kind = TerminatorKind::Return(None);
    Program {
        functions: vec![f],
        types: vec![enum_def(
            "E",
            vec![
                ("A", vec![]),
                ("B", vec![i32_ty()]),
                ("C", vec![i32_ty(), bool_ty()]),
            ],
        )],
    }
}
fn enum_errors(edit: impl FnOnce(&mut Program)) -> Vec<String> {
    let mut program = enum_program();
    edit(&mut program);
    program
        .validate()
        .unwrap_err()
        .into_iter()
        .map(|e| e.message)
        .collect()
}
fn set_new(p: &mut Program, variant: u32, payload: Vec<Operand>) {
    p.functions[0].blocks[0].instructions[1].kind = InstructionKind::EnumNew {
        ty: TypeId(0),
        variant,
        payload,
    };
}

#[test]
fn accepts_enum_creation_for_unit_and_payload_variants() {
    assert_eq!(enum_program().validate(), Ok(()));
    let mut p = enum_program();
    set_new(&mut p, 0, vec![]);
    assert_eq!(p.validate(), Ok(()));
}

#[test]
fn rejects_invalid_enum_creation() {
    let errors = enum_errors(|p| set_new(p, 3, vec![val(0, UseMode::Consume)]));
    assert!(
        has(&errors, "variant index 3 is out of range"),
        "{errors:?}"
    );
    let errors = enum_errors(|p| set_new(p, 1, vec![]));
    assert!(has(&errors, "operand count"), "{errors:?}");
    let errors = enum_errors(|p| set_new(p, 0, vec![val(0, UseMode::Consume)]));
    assert!(has(&errors, "operand count"), "{errors:?}");
    let errors = enum_errors(|p| {
        set_new(
            p,
            2,
            vec![val(0, UseMode::Consume), val(0, UseMode::Consume)],
        );
    });
    assert!(
        has(&errors, "differs from the declared payload type"),
        "{errors:?}"
    );
    let errors = enum_errors(|p| set_new(p, 1, vec![val(0, UseMode::Read)]));
    assert!(has(&errors, "must be consumed"), "{errors:?}");
    let errors = enum_errors(|p| p.functions[0].values[1] = i32_ty());
    assert!(has(&errors, "created enum type"), "{errors:?}");
    let errors = enum_errors(|p| p.functions[0].blocks[0].instructions[1].output = None);
    assert!(has(&errors, "requires an output"), "{errors:?}");
    let errors = enum_errors(|p| {
        p.functions[0].blocks[0].instructions[1].kind = InstructionKind::EnumNew {
            ty: TypeId(9),
            variant: 0,
            payload: vec![],
        };
    });
    assert!(has(&errors, "out of range"), "{errors:?}");
}

#[test]
fn rejects_out_of_range_and_mismatched_enum_type_ids() {
    let errors = enum_errors(|p| p.functions[0].locals[0].ty = Type::Enum(TypeId(5)));
    assert!(has(&errors, "out of range"), "{errors:?}");
    // StructNew on an enum type and EnumNew on a struct type are rejected.
    let errors = enum_errors(|p| {
        p.functions[0].blocks[0].instructions[1].kind = InstructionKind::StructNew {
            ty: TypeId(0),
            fields: vec![val(0, UseMode::Consume)],
        };
        p.functions[0].values[1] = Type::Struct(TypeId(0));
    });
    assert!(has(&errors, "names enum type"), "{errors:?}");
    let errors = enum_errors(|p| {
        p.types.push(struct_def("S", vec![("x", i32_ty())]));
        p.functions[0].blocks[0].instructions[1].kind = InstructionKind::EnumNew {
            ty: TypeId(1),
            variant: 0,
            payload: vec![],
        };
        p.functions[0].values[1] = Type::Enum(TypeId(1));
    });
    assert!(has(&errors, "names struct type"), "{errors:?}");
}

#[test]
fn validates_enum_definitions() {
    let mut p = enum_program();
    p.types[0] = enum_def("E", vec![]);
    let errors = p.validate().unwrap_err();
    assert!(errors.iter().any(|e| e.message.contains("has no variants")));
    let errors = enum_errors(|p| p.types[0] = enum_def("E", vec![("A", vec![]), ("A", vec![])]));
    assert!(has(&errors, "more than once"), "{errors:?}");
    for payload in [
        Type::Primitive(Primitive::Unit),
        Type::Reference {
            access: Access::Borrow,
            inner: Box::new(i32_ty()),
        },
        Type::Enum(TypeId(9)),
    ] {
        let errors = enum_errors(|p| p.types[0] = enum_def("E", vec![("A", vec![payload])]));
        assert!(has(&errors, "payload of variant"), "{errors:?}");
    }
}

#[test]
fn rejects_enums_that_contain_themselves_by_value() {
    let errors = enum_errors(|p| {
        p.types[0] = enum_def("E", vec![("A", vec![Type::Enum(TypeId(0))])]);
    });
    assert!(
        has(&errors, "enum 'E' contains itself by value"),
        "{errors:?}"
    );
    let errors = enum_errors(|p| {
        p.types[0] = enum_def(
            "E",
            vec![(
                "A",
                vec![Type::Array {
                    element: Box::new(Type::Enum(TypeId(0))),
                    len: 2,
                }],
            )],
        );
    });
    assert!(has(&errors, "contains itself by value"), "{errors:?}");
    let errors = enum_errors(|p| {
        p.types[0] = enum_def("E", vec![("A", vec![Type::Struct(TypeId(1))])]);
        p.types
            .push(struct_def("S", vec![("e", Type::Enum(TypeId(0)))]));
    });
    assert!(has(&errors, "contains itself by value"), "{errors:?}");
    // Nesting without a cycle is fine: an enum inside a struct inside an enum.
    let mut p = enum_program();
    p.types
        .push(struct_def("S", vec![("e", Type::Enum(TypeId(0)))]));
    p.types.push(enum_def(
        "F",
        vec![("X", vec![Type::Struct(TypeId(1)), Type::Enum(TypeId(0))])],
    ));
    assert_eq!(p.validate(), Ok(()));
}

#[test]
fn enums_are_aggregates_for_references_and_loads() {
    let mut p = enum_program();
    let f = &mut p.functions[0];
    f.values.push(Type::Reference {
        access: Access::Borrow,
        inner: Box::new(Type::Enum(TypeId(0))),
    });
    f.blocks[0].instructions.push(ins(
        Some(2),
        InstructionKind::Borrow {
            loan: LoanId(0),
            owner: loc(0, UseMode::Borrow),
            access: Access::Borrow,
        },
    ));
    assert_eq!(p.validate(), Ok(()));
    // A whole enum cannot be loaded; only a future tag/payload read can.
    let errors = enum_errors(|p| {
        let f = &mut p.functions[0];
        f.values.push(Type::Reference {
            access: Access::Borrow,
            inner: Box::new(Type::Enum(TypeId(0))),
        });
        f.values.push(Type::Enum(TypeId(0)));
        f.blocks[0].instructions.push(ins(
            Some(2),
            InstructionKind::Borrow {
                loan: LoanId(0),
                owner: loc(0, UseMode::Borrow),
                access: Access::Borrow,
            },
        ));
        f.blocks[0].instructions.push(ins(
            Some(3),
            InstructionKind::Load {
                reference: val(2, UseMode::Borrow),
            },
        ));
    });
    assert!(has(&errors, "load of a whole enum"), "{errors:?}");
}

#[test]
fn enum_typed_struct_fields_and_array_elements_are_valid() {
    let mut p = enum_program();
    p.types
        .push(struct_def("S", vec![("e", Type::Enum(TypeId(0)))]));
    p.functions[0].locals.push(Local {
        name: "xs".into(),
        ty: Type::Array {
            element: Box::new(Type::Enum(TypeId(0))),
            len: 3,
        },
        mutable: false,
        kind: memobits_ir::LocalKind::Ordinary,
        span: span(),
    });
    assert_eq!(p.validate(), Ok(()));
}

fn plain_block(terminator: TerminatorKind) -> Block {
    Block {
        parameters: vec![],
        instructions: vec![],
        terminator: Terminator {
            span: Some(span()),
            kind: terminator,
        },
    }
}

/// `enum_program` followed by `tag := EnumTag(e); switch tag` over E's three
/// variants into blocks 1 to 3, which each return. Value 2 is the tag.
fn switch_program(edit: impl FnOnce(&mut Program)) -> Vec<String> {
    let mut p = enum_program();
    let f = &mut p.functions[0];
    f.values.push(Type::Primitive(Primitive::U32));
    f.blocks[0].instructions.push(ins(
        Some(2),
        InstructionKind::EnumTag {
            base: operand(Source::Local(LocalId(0)), UseMode::Read),
        },
    ));
    let edge = |target: u32| Edge {
        target: BlockId(target),
        arguments: vec![],
    };
    f.blocks[0].terminator.kind = TerminatorKind::Switch {
        tag: val(2, UseMode::Read),
        ty: TypeId(0),
        targets: vec![(0, edge(1)), (1, edge(2)), (2, edge(3))],
        default: None,
    };
    for _ in 0..3 {
        f.blocks.push(plain_block(TerminatorKind::Return(None)));
    }
    edit(&mut p);
    match p.validate() {
        Ok(()) => vec![],
        Err(errors) => errors.into_iter().map(|e| e.message).collect(),
    }
}

fn switch_of(p: &mut Program) -> (&mut Vec<(u32, Edge)>, &mut Option<Edge>) {
    match &mut p.functions[0].blocks[0].terminator.kind {
        TerminatorKind::Switch {
            targets, default, ..
        } => (targets, default),
        _ => unreachable!(),
    }
}

#[test]
fn accepts_enum_tag_and_a_covering_switch() {
    assert_eq!(switch_program(|_| {}), Vec::<String>::new());
    // A default may replace some targets, or sit beside all of them.
    assert!(switch_program(|p| {
        let (targets, default) = switch_of(p);
        let edge = targets.pop().unwrap().1;
        *default = Some(edge);
    })
    .is_empty());
    assert!(switch_program(|p| {
        let (_, default) = switch_of(p);
        *default = Some(Edge {
            target: BlockId(1),
            arguments: vec![],
        });
    })
    .is_empty());
}

#[test]
fn rejects_invalid_switches() {
    let errors = switch_program(|p| {
        switch_of(p).0.pop();
    });
    assert!(
        has(&errors, "must list every variant or have a default"),
        "{errors:?}"
    );
    let errors = switch_program(|p| {
        let (targets, _) = switch_of(p);
        targets[1].0 = 0;
    });
    assert!(has(&errors, "variant 0 more than once"), "{errors:?}");
    let errors = switch_program(|p| {
        switch_of(p).0[2].0 = 9;
    });
    assert!(has(&errors, "variant 9 is out of range"), "{errors:?}");
    let errors = switch_program(|p| {
        switch_of(p).0[0].1.target = BlockId(40);
    });
    assert!(has(&errors, "out of range"), "{errors:?}");
    let errors = switch_program(|p| {
        switch_of(p).0[0].1.arguments = vec![val(0, UseMode::Read)];
    });
    assert!(has(&errors, "edge argument count"), "{errors:?}");
    let errors = switch_program(|p| {
        if let TerminatorKind::Switch { ty, .. } = &mut p.functions[0].blocks[0].terminator.kind {
            *ty = TypeId(7);
        }
    });
    assert!(has(&errors, "switch type"), "{errors:?}");
    // The tag must be a u32.
    let errors = switch_program(|p| {
        if let TerminatorKind::Switch { tag, .. } = &mut p.functions[0].blocks[0].terminator.kind {
            *tag = val(0, UseMode::Read);
        }
    });
    assert!(has(&errors, "switch tag must be u32"), "{errors:?}");
}

#[test]
fn rejects_invalid_enum_tags() {
    let errors = switch_program(|p| {
        p.functions[0].values[2] = i32_ty();
    });
    assert!(has(&errors, "enum tag output must be u32"), "{errors:?}");
    let errors = switch_program(|p| {
        p.functions[0].blocks[0].instructions[3].kind = InstructionKind::EnumTag {
            base: val(0, UseMode::Read),
        };
    });
    assert!(has(&errors, "enum tag base must be an enum"), "{errors:?}");
    // An owner must be read, not consumed.
    let errors = switch_program(|p| {
        p.functions[0].blocks[0].instructions[3].kind = InstructionKind::EnumTag {
            base: operand(Source::Local(LocalId(0)), UseMode::Consume),
        };
    });
    assert!(has(&errors, "enum tag base must be an enum"), "{errors:?}");
}

fn variant_extract(variant: u32, field: u32, mode: UseMode) -> InstructionKind {
    InstructionKind::VariantExtract {
        base: operand(Source::Local(LocalId(0)), mode),
        variant,
        field,
    }
}

#[test]
fn accepts_variant_extraction_of_payload_fields() {
    // E::C(i32, Bool): extract both, the last consuming the enum.
    let errors = switch_program(|p| {
        let f = &mut p.functions[0];
        f.values.push(i32_ty());
        f.values.push(bool_ty());
        f.blocks[3].instructions = vec![
            ins(Some(3), variant_extract(2, 0, UseMode::Read)),
            ins(Some(4), variant_extract(2, 1, UseMode::Consume)),
        ];
    });
    assert!(errors.is_empty(), "{errors:?}");
}

#[test]
fn rejects_invalid_variant_extractions() {
    let with = |kind: InstructionKind, out: Type| {
        switch_program(|p| {
            let f = &mut p.functions[0];
            f.values.push(out);
            f.blocks[3].instructions = vec![ins(Some(3), kind)];
        })
    };
    let errors = with(variant_extract(5, 0, UseMode::Read), i32_ty());
    assert!(
        has(&errors, "variant index 5 is out of range"),
        "{errors:?}"
    );
    let errors = with(variant_extract(1, 3, UseMode::Read), i32_ty());
    assert!(
        has(&errors, "payload index 3 is out of range"),
        "{errors:?}"
    );
    let errors = with(variant_extract(2, 1, UseMode::Read), i32_ty());
    assert!(has(&errors, "differs from the payload type"), "{errors:?}");
    let errors = with(variant_extract(1, 0, UseMode::Borrow), i32_ty());
    assert!(has(&errors, "must be read or consumed"), "{errors:?}");
    let errors = with(
        InstructionKind::VariantExtract {
            base: val(0, UseMode::Read),
            variant: 1,
            field: 0,
        },
        i32_ty(),
    );
    assert!(has(&errors, "must be an enum owner"), "{errors:?}");
}

fn variant_addr(variant: u32, field: u32, access: Access, mode: UseMode) -> InstructionKind {
    InstructionKind::VariantAddr {
        loan: LoanId(0),
        base: operand(Source::Local(LocalId(0)), mode),
        variant,
        field,
        access,
    }
}

fn ref_ty(access: Access, inner: Type) -> Type {
    Type::Reference {
        access,
        inner: Box::new(inner),
    }
}

#[test]
fn accepts_variant_addresses_of_payload_fields() {
    // E::C(i32, Bool): borrow both fields of the owner on the arm's path.
    let errors = switch_program(|p| {
        let f = &mut p.functions[0];
        f.values.push(ref_ty(Access::Borrow, i32_ty()));
        f.values.push(ref_ty(Access::Borrow, bool_ty()));
        let mut second = variant_addr(2, 1, Access::Borrow, UseMode::Borrow);
        if let InstructionKind::VariantAddr { loan, .. } = &mut second {
            *loan = LoanId(1);
        }
        f.blocks[3].instructions = vec![
            ins(Some(3), variant_addr(2, 0, Access::Borrow, UseMode::Borrow)),
            ins(Some(4), second),
        ];
    });
    assert!(errors.is_empty(), "{errors:?}");
}

#[test]
fn rejects_invalid_variant_addresses() {
    let with = |kind: InstructionKind, out: Type| {
        switch_program(|p| {
            let f = &mut p.functions[0];
            f.values.push(out);
            f.blocks[3].instructions = vec![ins(Some(3), kind)];
        })
    };
    let borrow_i32 = ref_ty(Access::Borrow, i32_ty());
    let errors = with(
        variant_addr(5, 0, Access::Borrow, UseMode::Borrow),
        borrow_i32.clone(),
    );
    assert!(
        has(&errors, "variant index 5 is out of range"),
        "{errors:?}"
    );
    let errors = with(
        variant_addr(1, 3, Access::Borrow, UseMode::Borrow),
        borrow_i32.clone(),
    );
    assert!(
        has(&errors, "payload index 3 is out of range"),
        "{errors:?}"
    );
    let errors = with(
        variant_addr(2, 1, Access::Borrow, UseMode::Borrow),
        borrow_i32.clone(),
    );
    assert!(has(&errors, "output type is incompatible"), "{errors:?}");
    // The output access must be the requested one.
    let errors = with(
        variant_addr(1, 0, Access::Borrow, UseMode::Borrow),
        ref_ty(Access::Share, i32_ty()),
    );
    assert!(has(&errors, "output type is incompatible"), "{errors:?}");
    // The base mode must match the access.
    let errors = with(
        variant_addr(1, 0, Access::Borrow, UseMode::Read),
        borrow_i32.clone(),
    );
    assert!(has(&errors, "base mode does not match"), "{errors:?}");
    // The base must be an enum.
    let errors = with(
        InstructionKind::VariantAddr {
            loan: LoanId(0),
            base: val(0, UseMode::Borrow),
            variant: 1,
            field: 0,
            access: Access::Borrow,
        },
        borrow_i32.clone(),
    );
    assert!(
        has(&errors, "must be an enum owner or enum reference"),
        "{errors:?}"
    );
    // Two addresses may not reuse a loan id.
    let errors = switch_program(|p| {
        let f = &mut p.functions[0];
        f.values.push(borrow_i32.clone());
        f.values.push(borrow_i32.clone());
        f.blocks[2].instructions = vec![
            ins(Some(3), variant_addr(1, 0, Access::Borrow, UseMode::Borrow)),
            ins(Some(4), variant_addr(1, 0, Access::Borrow, UseMode::Borrow)),
        ];
    });
    assert!(
        has(&errors, "loan ID is defined more than once"),
        "{errors:?}"
    );
}

#[test]
fn an_aggregate_variant_extraction_must_be_followed_by_a_consuming_use() {
    let array = Type::Array {
        element: Box::new(i32_ty()),
        len: 2,
    };
    let build = |last: UseMode| {
        let array = array.clone();
        switch_program(move |p| {
            if let TypeDefKind::Enum { variants } = &mut p.types[0].kind {
                variants.push(VariantDef {
                    name: "D".into(),
                    payload: vec![array.clone(), i32_ty()],
                });
            }
            let f = &mut p.functions[0];
            f.values.push(array);
            f.values.push(i32_ty());
            f.blocks[3].instructions = vec![
                ins(Some(3), variant_extract(3, 0, UseMode::Read)),
                ins(Some(4), variant_extract(3, 1, last)),
            ];
            // The new variant 3 goes to the default.
            *switch_of(p).1 = Some(Edge {
                target: BlockId(3),
                arguments: vec![],
            });
        })
    };
    assert!(build(UseMode::Consume).is_empty());
    let errors = build(UseMode::Read);
    assert!(
        has(&errors, "must be followed by a consuming use"),
        "{errors:?}"
    );
}

/// `enum E { S(String), N(i32) }` plus a function whose only parameter is a
/// borrowed reference to `holder`. `path` instructions turn that reference
/// into an `E` value (value id 0 is the address chain's last load); the
/// extraction under test reads `variant`.
fn borrowed_payload_program(
    holder: Type,
    holder_def: Option<TypeDef>,
    address_chain: impl FnOnce(&mut Vec<Type>) -> Vec<Instruction>,
    variant: u32,
) -> Vec<String> {
    let enum_ty = Type::Enum(TypeId(0));
    let mut f = function();
    f.signature.parameters = vec![ParameterType {
        access: Access::Borrow,
        ty: holder.clone(),
    }];
    f.signature.result = Box::new(Type::Primitive(Primitive::Unit));
    f.parameter_locals = vec![LocalId(0)];
    f.locals = vec![Local {
        name: "holder".into(),
        ty: ref_ty(Access::Borrow, holder),
        mutable: false,
        kind: memobits_ir::LocalKind::Ordinary,
        span: span(),
    }];
    f.values = vec![];
    let mut instructions = address_chain(&mut f.values);
    let loaded = (f.values.len() - 1) as u32;
    assert_eq!(f.values[loaded as usize], enum_ty);
    let extracted = f.values.len() as u32;
    f.values
        .push(if variant == 0 { Type::String } else { i32_ty() });
    instructions.push(ins(
        Some(extracted),
        InstructionKind::VariantExtract {
            base: val(loaded, UseMode::Read),
            variant,
            field: 0,
        },
    ));
    f.blocks[0].instructions = instructions;
    f.blocks[0].terminator.kind = TerminatorKind::Return(None);
    let mut types = vec![enum_def(
        "E",
        vec![("S", vec![Type::String]), ("N", vec![i32_ty()])],
    )];
    types.extend(holder_def);
    match (Program {
        functions: vec![f],
        types,
    })
    .validate()
    {
        Ok(()) => vec![],
        Err(errors) => errors.into_iter().map(|e| e.message).collect(),
    }
}

const BORROWED_PAYLOAD: &str = "cannot be extracted from borrowed, field or array-element storage";

fn direct_load_chain(values: &mut Vec<Type>) -> Vec<Instruction> {
    values.push(Type::Enum(TypeId(0)));
    vec![ins(
        Some(0),
        InstructionKind::Load {
            reference: loc(0, UseMode::Borrow),
        },
    )]
}

fn field_load_chain(values: &mut Vec<Type>) -> Vec<Instruction> {
    values.push(ref_ty(Access::Borrow, Type::Enum(TypeId(0))));
    values.push(Type::Enum(TypeId(0)));
    vec![
        ins(
            Some(0),
            InstructionKind::FieldAddr {
                loan: LoanId(0),
                base: loc(0, UseMode::Borrow),
                field: 0,
                access: Access::Borrow,
            },
        ),
        ins(
            Some(1),
            InstructionKind::Load {
                reference: val(0, UseMode::Borrow),
            },
        ),
    ]
}

fn element_load_chain(values: &mut Vec<Type>) -> Vec<Instruction> {
    values.push(i32_ty());
    values.push(ref_ty(Access::Borrow, Type::Enum(TypeId(0))));
    values.push(Type::Enum(TypeId(0)));
    vec![
        ins(
            Some(0),
            InstructionKind::Constant(Constant::Integer("0".into())),
        ),
        ins(
            Some(1),
            InstructionKind::ElementAddr {
                bounds_proven: false,
                loan: LoanId(0),
                base: loc(0, UseMode::Borrow),
                index: val(0, UseMode::Read),
                access: Access::Borrow,
            },
        ),
        ins(
            Some(2),
            InstructionKind::Load {
                reference: val(1, UseMode::Borrow),
            },
        ),
    ]
}

#[test]
fn rejects_heap_payload_extraction_from_borrowed_enum() {
    let errors = borrowed_payload_program(
        ref_ty(Access::Borrow, Type::Enum(TypeId(0))),
        None,
        direct_load_chain,
        0,
    );
    assert!(has(&errors, BORROWED_PAYLOAD), "{errors:?}");
}

#[test]
fn rejects_heap_payload_extraction_from_struct_field() {
    let holder = struct_def("H", vec![("e", Type::Enum(TypeId(0)))]);
    let errors =
        borrowed_payload_program(Type::Struct(TypeId(1)), Some(holder), field_load_chain, 0);
    assert!(has(&errors, BORROWED_PAYLOAD), "{errors:?}");
}

#[test]
fn rejects_heap_payload_extraction_from_array_element() {
    let holder = Type::Array {
        element: Box::new(Type::Enum(TypeId(0))),
        len: 2,
    };
    let errors = borrowed_payload_program(holder, None, element_load_chain, 0);
    assert!(has(&errors, BORROWED_PAYLOAD), "{errors:?}");
}

#[test]
fn accepts_scalar_payload_extraction_from_borrowed_storage() {
    let errors = borrowed_payload_program(
        ref_ty(Access::Borrow, Type::Enum(TypeId(0))),
        None,
        direct_load_chain,
        1,
    );
    assert!(!has(&errors, BORROWED_PAYLOAD), "{errors:?}");
}
