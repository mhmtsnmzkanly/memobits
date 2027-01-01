use super::*;

#[test]
fn fixed_heap_estimator_matches_allocator_size_classes() {
    assert_eq!(allocator_block_size(1).unwrap(), 4);
    assert_eq!(allocator_block_size(32).unwrap(), 32);
    assert_eq!(allocator_block_size(33).unwrap(), 40);
    assert_eq!(allocator_block_size(65).unwrap(), 80);
    assert_eq!(allocator_block_size(65_537).unwrap(), 65_540);
}

#[cfg(test)]
mod frame_layout_tests {
    use super::*;
    use memobits_ir::{Block, CanonicalFunction, LoanId, Local, Signature, TypeId};

    #[test]
    fn large_string_tuple_array_layout_does_not_expand_per_element_offsets() {
        let layouts = [StructLayout {
            size: 16,
            align: 8,
            offsets: Vec::new(),
            fields: Vec::new(),
            enum_layout: None,
            error_identity: None,
            has_string_fields: true,
            is_tuple: true,
            is_owner_transport: true,
        }];
        let ty = Type::Array {
            element: Box::new(Type::Struct(TypeId(0))),
            len: 1_000_000,
        };

        assert_eq!(
            type_layout(&|id| layouts.get(id as usize), &ty).unwrap(),
            (16_000_000, 8)
        );
    }

    #[test]
    fn bounds_facts_require_an_unchanged_register_and_sufficient_length() {
        let scalar = Type::Primitive(Primitive::I32);
        let array = |len| Type::Array {
            element: Box::new(scalar.clone()),
            len,
        };
        let types = vec![scalar.clone(), array(2), array(8), scalar.clone()];
        let f = fixture(types.clone(), vec![]);
        let layout = FrameLayout::for_function(&f).unwrap();
        let op = |n| Operand {
            source: Source::Local(LocalId(n)),
            mode: memobits_ir::UseMode::Borrow,
            span: None,
        };
        let addr = |a, i| InstructionKind::ElementAddr {
            base: op(a),
            index: op(i),
            bounds_proven: false,
            loan: LoanId(0),
            access: memobits_ir::Access::Borrow,
        };
        let mut proof = CheckedIndex::default();
        assert!(!proof.observe(&addr(2, 0), None, &f, &layout));
        assert!(!proof.observe(&addr(1, 0), None, &f, &layout));
        assert!(proof.observe(&addr(2, 0), None, &f, &layout));
        assert!(!proof.observe(&addr(1, 3), None, &f, &layout));
        let assign = InstructionKind::Assign {
            target: LocalId(3),
            value: op(0),
            initialize: false,
        };
        assert!(!proof.observe(&assign, None, &f, &layout));
        assert!(!proof.observe(&addr(1, 3), None, &f, &layout));
        assert!(!proof.observe(&addr(1, 3), Some(LocalId(3)), &f, &layout));
        assert!(!proof.observe(&addr(1, 3), None, &f, &layout));
        let borrowed = fixture(types, vec![Source::Local(LocalId(3))]);
        let slots = FrameLayout::for_function(&borrowed).unwrap();
        assert!(!proof.observe(&addr(1, 3), None, &borrowed, &slots));
    }

    fn fixture(local_types: Vec<Type>, owners: Vec<Source>) -> Function {
        let span = Span {
            source: memobits_diagnostics::SourceId(7),
            start: 3,
            end: 8,
        };
        let locals = local_types
            .iter()
            .enumerate()
            .map(|(index, ty)| Local {
                name: format!("owner_{index}"),
                ty: ty.clone(),
                mutable: true,
                kind: memobits_ir::LocalKind::Ordinary,
                span,
            })
            .collect::<Vec<_>>();
        let mut values = Vec::new();
        let instructions = owners
            .into_iter()
            .enumerate()
            .map(|(index, source)| {
                let inner = match source {
                    Source::Local(local) => local_types
                        .get(local.0 as usize)
                        .cloned()
                        .unwrap_or(Type::Primitive(Primitive::I32)),
                    _ => Type::Primitive(Primitive::I32),
                };
                values.push(Type::Reference {
                    access: memobits_ir::Access::Borrow,
                    inner: Box::new(inner),
                });
                Instruction {
                    span: Some(span),
                    output: Some(memobits_ir::ValueId(index as u32)),
                    kind: InstructionKind::Borrow {
                        loan: LoanId(index as u32),
                        owner: Operand {
                            source,
                            mode: memobits_ir::UseMode::Borrow,
                            span: Some(span),
                        },
                        access: memobits_ir::Access::Borrow,
                    },
                }
            })
            .collect();
        Function {
            path: CanonicalFunction {
                package: "fixture".into(),
                module: vec!["layout".into()],
                name: "test".into(),
            },
            span,
            signature: Signature {
                parameters: vec![],
                result: Box::new(Type::Primitive(Primitive::Unit)),
                borrowed_result_source: None,
            },
            parameter_locals: vec![],
            locals,
            values,
            blocks: vec![Block {
                parameters: vec![],
                instructions,
                terminator: memobits_ir::Terminator {
                    span: Some(span),
                    kind: TerminatorKind::Return(None),
                },
            }],
            entry: BlockId(0),
        }
    }

    #[test]
    fn cells_are_collected_once_and_aligned_by_local_identity() {
        let types = [
            Primitive::I8,
            Primitive::I16,
            Primitive::I32,
            Primitive::I64,
            Primitive::F32,
            Primitive::F64,
        ]
        .into_iter()
        .map(Type::Primitive)
        .collect();
        let owners = vec![
            Source::Local(LocalId(5)),
            Source::Local(LocalId(0)),
            Source::Local(LocalId(3)),
            Source::Local(LocalId(2)),
            Source::Local(LocalId(4)),
            Source::Local(LocalId(1)),
            Source::Local(LocalId(0)),
        ];
        let function = fixture(types, owners);
        let layout = FrameLayout::for_function(&function).unwrap();
        let expected = [
            (0, 0, 1),
            (1, 2, 2),
            (2, 4, 4),
            (3, 8, 8),
            (4, 16, 4),
            (5, 24, 8),
        ];
        assert_eq!(layout.slots.len(), expected.len());
        for (local, offset, size) in expected {
            let slot = layout.slots.get(&local).unwrap();
            assert_eq!((slot.offset, slot.size), (offset, size));
            assert_eq!(slot.offset % slot.align, 0);
        }
        assert_eq!(layout.size, 32);
        let mut ends = layout
            .slots
            .values()
            .map(|slot| slot.offset..slot.offset + slot.size)
            .collect::<Vec<_>>();
        ends.sort_by_key(|range| range.start);
        assert!(ends.windows(2).all(|pair| pair[0].end <= pair[1].start));
        assert!(ends.iter().all(|range| range.end <= layout.size));

        let rebuilt = FrameLayout::for_function(&fixture(
            function
                .locals
                .iter()
                .map(|local| local.ty.clone())
                .collect(),
            vec![
                Source::Local(LocalId(0)),
                Source::Local(LocalId(1)),
                Source::Local(LocalId(2)),
                Source::Local(LocalId(3)),
                Source::Local(LocalId(4)),
                Source::Local(LocalId(5)),
            ],
        ))
        .unwrap();
        assert_eq!(layout, rebuilt);
    }

    #[test]
    fn no_owner_borrows_need_no_frame_and_alignment_is_checked() {
        let function = fixture(vec![Type::Primitive(Primitive::I32)], vec![]);
        assert_eq!(FrameLayout::for_function(&function).unwrap().size, 0);
        assert_eq!(align_up(0, 8), Some(0));
        assert_eq!(align_up(9, 8), Some(16));
        assert_eq!(align_up(u32::MAX, 8), None);
    }

    fn reference(access: memobits_ir::Access, inner: Type) -> Type {
        Type::Reference {
            access,
            inner: Box::new(inner),
        }
    }

    #[test]
    fn reference_handles_reuse_addresses_and_owners_remain_deterministic() {
        use memobits_ir::{Access, ValueId};
        let types = vec![
            Type::Primitive(Primitive::I8),
            reference(Access::Borrow, Type::Primitive(Primitive::I32)),
            Type::Primitive(Primitive::I64),
        ];
        let mut function = fixture(
            types.clone(),
            vec![
                Source::Local(LocalId(2)),
                Source::Local(LocalId(1)),
                Source::Value(ValueId(0)),
                Source::Local(LocalId(0)),
            ],
        );
        function.values[0] = reference(Access::Share, Type::Primitive(Primitive::I16));
        let layout = FrameLayout::for_function(&function).unwrap();
        assert_eq!(
            layout,
            FrameLayout::for_function(&fixture(
                types,
                vec![Source::Local(LocalId(0)), Source::Local(LocalId(2))]
            ))
            .unwrap()
        );
        assert_eq!(layout.slots[&2].offset, 8);
        assert_eq!(layout.size, 16);
    }

    #[test]
    fn unsupported_roots_and_invalid_ids_are_rejected_with_spans() {
        use memobits_ir::{Access, ValueId};
        let primitive = Type::Primitive(Primitive::I32);
        let cases = [
            (
                primitive.clone(),
                Source::Value(ValueId(0)),
                "primitive temporary",
            ),
            (
                primitive.clone(),
                Source::Value(ValueId(99)),
                "out of range",
            ),
            (
                primitive.clone(),
                Source::Local(LocalId(99)),
                "out of range",
            ),
            (
                primitive.clone(),
                Source::Function(FunctionId(0)),
                "function",
            ),
            (
                Type::Primitive(Primitive::Unit),
                Source::Local(LocalId(0)),
                "Unit",
            ),
            (
                reference(Access::Owned, primitive.clone()),
                Source::Local(LocalId(0)),
                "Owned",
            ),
            (
                reference(Access::Borrow, reference(Access::Borrow, primitive)),
                Source::Local(LocalId(0)),
                "nested",
            ),
        ];
        for (ty, source, message) in cases {
            let mut function = fixture(vec![ty.clone()], vec![source]);
            function.values[0] = ty;
            let error = FrameLayout::for_function(&function).unwrap_err();
            assert!(error.message.contains(message), "{error:?}");
            assert_eq!(error.span, Some(function.span));
        }
    }

    #[test]
    fn source_call_reborrows_need_only_owner_cells() {
        let source = "fn read(x: borrow i32) -> i32 { x + 0 } fn relay(x: borrow i32) -> i32 { read(x) } fn main() -> i32 { let x := 1; let r := x.borrow(); read(r) + read(x.borrow()) }";
        let parsed = memobits_syntax::parse(memobits_diagnostics::SourceId(0), source);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let program =
            memobits_analysis::lower_module(&parsed.module, "test", &["main".into()]).unwrap();
        assert!(memobits_ownership::check_ownership(&program).is_empty());
        let mut saw_local_reborrow = false;
        let mut saw_value_reborrow = false;
        for function in &program.functions {
            let layout = FrameLayout::for_function(function).unwrap();
            if function.path.name == "main" {
                assert_eq!(layout.slots.len(), 1);
                assert_eq!(layout.size, 16);
            } else {
                assert!(layout.slots.is_empty());
                assert_eq!(layout.size, 0);
            }
            for instruction in function.blocks.iter().flat_map(|block| &block.instructions) {
                if let InstructionKind::Borrow { owner, .. } = &instruction.kind {
                    match owner.source {
                        Source::Local(local)
                            if matches!(
                                function.locals[local.0 as usize].ty,
                                Type::Reference { .. }
                            ) =>
                        {
                            saw_local_reborrow = true
                        }
                        Source::Value(value)
                            if matches!(
                                function.values[value.0 as usize],
                                Type::Reference { .. }
                            ) =>
                        {
                            saw_value_reborrow = true
                        }
                        _ => {}
                    }
                }
            }
        }
        assert!(saw_local_reborrow);
        assert!(saw_value_reborrow);
        assert!(compile(&program, &BTreeMap::new()).is_ok());
    }
}

#[cfg(test)]
mod activation_tests {
    use super::*;
    use wasmi::{Engine, Linker, Module, Store};

    fn lower(source: &str) -> Program {
        let parsed = memobits_syntax::parse(memobits_diagnostics::SourceId(0), source);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        memobits_analysis::lower_module(&parsed.module, "test", &["main".into()]).unwrap()
    }

    fn instance(bytes: &[u8]) -> (Store<()>, wasmi::Instance) {
        wasmparser::validate(bytes).unwrap();
        let engine = Engine::default();
        let module = Module::new(&engine, bytes).unwrap();
        let mut store = Store::new(&engine, ());
        let instance = Linker::new(&engine)
            .instantiate_and_start(&mut store, &module)
            .unwrap();
        (store, instance)
    }

    #[test]
    fn direct_store_drops_the_previous_elements_and_transfers_the_replacement() {
        for ty in ["array<string, 1>", "List<string>"] {
            let mut program = lower(&format!(
                r#"fn reset(row: share {ty}) {{ let replacement: {ty} = ["next!"]; }}
                   fn main() -> i32 {{
                       let old := "he".concat("ap");
                       var row: {ty} = [old];
                       reset(row.share());
                       row[0].len() as i32
                   }}"#
            ));
            // Source assignments now lower to SwapPlaces. Exercise Store
            // directly with a consumed local followed by its lexical end.
            let reset = program
                .functions
                .iter_mut()
                .find(|f| f.path.name == "reset")
                .unwrap();
            let slot = LocalId(
                reset
                    .locals
                    .iter()
                    .position(|l| l.name == "replacement")
                    .unwrap() as u32,
            );
            let instructions = &mut reset.blocks[0].instructions;
            let init = instructions.iter().position(|inst| {
                matches!(inst.kind, InstructionKind::Assign { target, initialize: true, .. } if target == slot)
            }).unwrap();
            let operand = |local, mode| Operand {
                source: Source::Local(local),
                mode,
                span: Some(reset.span),
            };
            instructions.insert(
                init + 1,
                Instruction {
                    span: Some(reset.span),
                    output: None,
                    kind: InstructionKind::Store {
                        reference: operand(reset.parameter_locals[0], UseMode::Share),
                        value: operand(slot, UseMode::Consume),
                    },
                },
            );
            for fixed in [Some(1), None] {
                let (mut store, instance, start) = observed_instance(&program, fixed);
                let main = instance.get_typed_func::<(), i32>(&store, "main").unwrap();
                let mut warm = None;
                for _ in 0..32 {
                    assert_eq!(main.call(&mut store, ()).unwrap(), 5);
                    let counts = heap_counts(&store, instance, start);
                    assert_eq!(counts.0, 0, "{ty}");
                    assert!(counts.1 > 0);
                    assert_eq!(counts, *warm.get_or_insert(counts));
                }
            }
        }
    }

    #[test]
    fn emission_uses_the_typed_programs_complete_heap_summary() {
        let program = lower(
            r#"
            fn inc(x: i32) -> i32 { x + 1 }
            fn make() -> string { let s := "a".concat("b"); s }
            fn main() -> i32 {
                let f := inc;
                let text := make();
                f(text.len() as i32)
            }
        "#,
        );
        validate_input(&program).unwrap();
        let checked = validated_emission(&program).unwrap();
        assert!(std::ptr::eq(checked.checked().program(), &program));
        assert!(checked.strings() == program.heap_strings());
        assert!(!checked.strings()[2].locals.is_empty());
        let exports = BTreeMap::from([("main".to_owned(), FunctionId(2))]);
        let options = CompileOptions::default();
        let cold = compile_traced(&program, &exports, &options).unwrap();
        let mut cache = BodyCache::default();
        for _ in 0..2 {
            let cached = compile_core_cached(
                &program,
                Output::Library(&exports),
                &options,
                ExportAbi::Bare,
                Some(&mut cache),
            )
            .unwrap();
            assert_eq!(cached, cold);
        }
        let (mut store, instance) = instance(&cold.bytes);
        let main = instance.get_typed_func::<(), i32>(&store, "main").unwrap();
        assert_eq!(main.call(&mut store, ()).unwrap(), 3);
    }

    #[test]
    fn function_names_are_per_emission_and_do_not_change_cached_bodies() {
        let program = lower(
            r#"fn helper() -> i32 {
            let whole := 7 as i32;
            let text := "{whole:>3}";
            text.len() as i32
        }
        fn main() -> i32 { helper() }"#,
        );
        let exports = BTreeMap::from([("main".into(), FunctionId(1))]);
        let options = CompileOptions::default();
        let emit = |cache: &mut BodyCache| {
            compile_core_cached(
                &program,
                Output::Library(&exports),
                &options,
                ExportAbi::Bare,
                Some(cache),
            )
            .unwrap()
            .bytes
        };
        let mut cache = BodyCache::default();
        let plain = emit(&mut cache);
        let snapshot = cache.snapshot([0; 32]).unwrap();
        cache.set_function_names(true);
        let named = emit(&mut cache);
        assert_eq!(cache.hits(), cache.len());
        assert_eq!(snapshot, cache.snapshot([0; 32]).unwrap());
        assert!(named.starts_with(&plain));
        wasmparser::validate(&named).unwrap();
        let mut labels = Vec::new();
        let mut functions = 0;
        for payload in wasmparser::Parser::new(0).parse_all(&named) {
            match payload.unwrap() {
                wasmparser::Payload::CodeSectionStart { count, .. } => functions = count,
                wasmparser::Payload::CustomSection(section) => {
                    if let wasmparser::KnownCustom::Name(reader) = section.as_known() {
                        for item in reader {
                            if let wasmparser::Name::Function(map) = item.unwrap() {
                                for entry in map {
                                    let entry = entry.unwrap();
                                    assert_eq!(entry.index as usize, labels.len());
                                    labels.push(entry.name);
                                }
                            }
                        }
                    }
                }
                _ => {}
            }
        }
        assert_eq!(labels.len(), functions as usize);
        assert!(labels.contains(&"test::main::helper"));
        assert!(labels.contains(&"heap::reserve"));
        assert!(labels.contains(&"format::fill_write"));
        assert!(!labels.contains(&"heap::copy_ranges"));
        cache.set_function_names(false);
        assert_eq!(emit(&mut cache), plain);
        let mut restored = BodyCache::from_trusted_snapshot(&snapshot, [0; 32]).unwrap();
        assert_eq!(emit(&mut restored), plain);
    }

    #[test]
    fn heap_copy_is_selected_only_for_owned_range_copies() {
        let exports = BTreeMap::from([("main".into(), FunctionId(0))]);
        for (source, copies, expected) in [
            (
                r#"use alloc::List;
                fn main() -> i32 {
                    var items: List<i32> = [];
                    items.push(42);
                    items.len() as i32
                }"#,
                false,
                1,
            ),
            (
                r#"fn main() -> i32 {
                    let word := "a".concat("b");
                    word.len() as i32
                }"#,
                true,
                2,
            ),
            (
                r#"fn main() -> i32 {
                    let word := "abc";
                    match word.slice(1, 1) { Some(part) => part.len() as i32, None => 1 }
                }"#,
                true,
                0,
            ),
        ] {
            let output =
                compile_traced(&lower(source), &exports, &CompileOptions::default()).unwrap();
            // Only the range copier takes five i32s in these modules.
            let mut has_copy = false;
            for payload in wasmparser::Parser::new(0).parse_all(&output.bytes) {
                if let wasmparser::Payload::TypeSection(types) = payload.unwrap() {
                    has_copy = types
                        .into_iter_err_on_gc_types()
                        .any(|ty| ty.unwrap().params() == [wasmparser::ValType::I32; 5]);
                }
            }
            assert_eq!(has_copy, copies);
            let (mut store, instance) = instance(&output.bytes);
            let main = instance.get_typed_func::<(), i32>(&store, "main").unwrap();
            assert_eq!(main.call(&mut store, ()).unwrap(), expected);
        }
    }

    #[test]
    fn interpolation_selects_only_required_helpers() {
        let source = r#"fn main() -> i32 {
            let flag := true;
            let letter := 'a';
            let whole := 7 as i32;
            let point := 7 as f64;
            let text := "{flag}{letter}{flag:>6}{whole:04}{point:.2}{whole:>5}";
            text.len() as i32
        }"#;
        let original = lower(source);
        let exports = BTreeMap::from([("main".into(), FunctionId(0))]);
        let mut cache = BodyCache::default();
        let mut base = None;
        // Keep all signatures stable, including the synthesized formatter.
        for (part, extra, length) in [
            (0, 0, 4),
            (1, 1, 1),
            (2, 1, 6),
            (3, 2, 4),
            (4, float_format::FUNCTION_COUNT, 4),
            (5, 3, 5),
        ] {
            let mut program = original.clone();
            let mut changed = false;
            for function in &mut program.functions {
                for inst in function.blocks.iter_mut().flat_map(|b| &mut b.instructions) {
                    if let InstructionKind::InitInterpolatedString { parts, .. } = &mut inst.kind {
                        assert_eq!(parts.len(), 6);
                        parts.swap(0, part);
                        parts.truncate(1);
                        changed = true;
                    }
                }
            }
            assert!(changed);
            let options = CompileOptions::default();
            let cold = compile_traced(&program, &exports, &options).unwrap();
            let cached = compile_core_cached(
                &program,
                Output::Library(&exports),
                &options,
                ExportAbi::Bare,
                Some(&mut cache),
            )
            .unwrap();
            assert_eq!(cached, cold);
            let count = wasmparser::Parser::new(0)
                .parse_all(&cold.bytes)
                .find_map(|payload| match payload.unwrap() {
                    wasmparser::Payload::CodeSectionStart { count, .. } => Some(count),
                    _ => None,
                })
                .unwrap();
            assert_eq!(count, *base.get_or_insert(count) + extra);
            let (mut store, instance) = instance(&cold.bytes);
            let main = instance.get_typed_func::<(), i32>(&store, "main").unwrap();
            assert_eq!(main.call(&mut store, ()).unwrap(), length);
        }
    }

    #[test]
    fn cached_character_writer_tracks_sibling_integer_helpers() {
        let original = lower(
            r#"fn letters() -> i32 {
                let c := 'é'; let text := "{c}"; text.len() as i32
            }
            fn main() -> i32 {
                let n := 7; let flag := true; let text := "{flag}{n}";
                letters() + text.len() as i32
            }"#,
        );
        let exports = BTreeMap::from([("main".into(), FunctionId(1))]);
        let options = CompileOptions::default();
        let mut cache = BodyCache::default();
        for (part, expected) in [(0, 6), (1, 3), (0, 6)] {
            let mut program = original.clone();
            for inst in program
                .functions
                .iter_mut()
                .flat_map(|f| &mut f.blocks)
                .flat_map(|b| &mut b.instructions)
            {
                if let InstructionKind::InitInterpolatedString { parts, .. } = &mut inst.kind {
                    if parts.len() == 2 {
                        parts.swap(0, part);
                        parts.truncate(1);
                    }
                }
            }
            let cold = compile_traced(&program, &exports, &options).unwrap();
            let cached = compile_core_cached(
                &program,
                Output::Library(&exports),
                &options,
                ExportAbi::Bare,
                Some(&mut cache),
            )
            .unwrap();
            assert_eq!(cold, cached);
            let (mut store, instance) = instance(&cached.bytes);
            let main = instance.get_typed_func::<(), i32>(&store, "main").unwrap();
            assert_eq!(main.call(&mut store, ()).unwrap(), expected);
        }
    }

    #[test]
    fn cached_owner_cleanup_tracks_float_formatter_indices() {
        let source = r#"use alloc::List;
            type Node { children: List<Node> }
            fn owner() -> i32 {
                var node := Node { children: [] };
                node.children.push(Node { children: [] });
                let moved := node;
                moved.children.len() as i32
            }
            fn main() -> i32 {
                let whole := 7 as i32;
                let point := 7 as f64;
                let text := "{whole}{point}";
                owner() + text.len() as i32
            }"#;
        let float = lower(source);
        // Change only the interpolation body. Changing the source instead
        // would also change the signature of the synthesized formatter.
        let mut integer = float.clone();
        let mut changed = false;
        for function in &mut integer.functions {
            for inst in function.blocks.iter_mut().flat_map(|b| &mut b.instructions) {
                if let InstructionKind::InitInterpolatedString { parts, .. } = &mut inst.kind {
                    parts.truncate(1);
                    changed = true;
                }
            }
        }
        assert!(changed);
        assert_eq!(integer.functions[0], float.functions[0]);
        let exports = BTreeMap::from([("main".into(), FunctionId(1))]);
        let options = CompileOptions::default();
        let mut cache = BodyCache::default();
        // Enabling and removing float formatting both move the release,
        // clear and drain helpers called by the unchanged owner function.
        for (program, expected) in [(&integer, 2), (&float, 3), (&integer, 2)] {
            let cold = compile_traced(program, &exports, &options).unwrap();
            for warm in [false, true] {
                let cached = compile_core_cached(
                    program,
                    Output::Library(&exports),
                    &options,
                    ExportAbi::Bare,
                    Some(&mut cache),
                )
                .unwrap();
                assert!(cached == cold, "cached emission differs from a fresh build");
                if warm {
                    // Include any reachable functions synthesized by lowering.
                    assert!(cache.len() >= 2);
                    assert_eq!(cache.hits(), cache.len());
                }
                let (mut store, instance) = instance(&cached.bytes);
                let main = instance.get_typed_func::<(), i32>(&store, "main").unwrap();
                assert_eq!(main.call(&mut store, ()).unwrap(), expected);
            }
        }
    }

    #[test]
    fn emission_preserves_structural_then_ownership_diagnostics() {
        let mut program = lower("fn main() { let x := [1]; let y := x; let z := x; }");
        let exports = BTreeMap::from([("main".to_owned(), FunctionId(0))]);
        for malformed in [false, true] {
            if malformed {
                program.functions[0].entry = BlockId(100);
            }
            let expected = validate_input(&program).unwrap_err();
            assert_eq!(compile(&program, &exports).unwrap_err(), expected);
            assert_eq!(
                expected.iter().any(|d| d.code.to_string() == "BE001"),
                !malformed
            );
        }
    }

    #[test]
    fn forward_only_branches_do_not_enter_a_dispatch_loop() {
        let exports = BTreeMap::from([("main".into(), FunctionId(0))]);
        for (body, needs_loop) in [
            ("if x == 0 { 42 } else { 0 }", false),
            ("var y := x; loop if y < 42 { y = y + 1; } y", true),
        ] {
            let program = lower(&format!("fn main(x: i32) -> i32 {{ {body} }}"));
            let wasm = compile(&program, &exports).unwrap();
            let mut has_loop = false;
            for payload in wasmparser::Parser::new(0).parse_all(&wasm) {
                if let wasmparser::Payload::CodeSectionEntry(body) = payload.unwrap() {
                    has_loop |= body
                        .get_operators_reader()
                        .unwrap()
                        .into_iter()
                        .any(|op| matches!(op.unwrap(), wasmparser::Operator::Loop { .. }));
                }
            }
            assert_eq!(has_loop, needs_loop);
            let (mut store, instance) = instance(&wasm);
            let main = instance.get_typed_func::<i32, i32>(&store, "main").unwrap();
            assert_eq!(main.call(&mut store, 0).unwrap(), 42);
        }
    }

    #[test]
    fn comparison_feeds_branch_without_temporary_locals() {
        let program = lower("fn main(x: i32) -> i32 { if x < 17 { 11 } else { 22 } }");
        let exports = BTreeMap::from([("main".into(), FunctionId(0))]);
        let wasm = compile(&program, &exports).unwrap();
        let mut found = false;
        for payload in wasmparser::Parser::new(0).parse_all(&wasm) {
            if let wasmparser::Payload::CodeSectionEntry(body) = payload.unwrap() {
                use wasmparser::Operator::*;
                let ops = body
                    .get_operators_reader()
                    .unwrap()
                    .into_iter()
                    .collect::<Result<Vec<_>, _>>()
                    .unwrap();
                found |= ops.windows(4).any(|ops| {
                    matches!(
                        ops,
                        [LocalGet { .. }, I32Const { value: 17 }, I32GeS, BrIf { .. }]
                    )
                });
            }
        }
        assert!(found);
        let (mut store, instance) = instance(&wasm);
        let main = instance.get_typed_func::<i32, i32>(&store, "main").unwrap();
        for (x, result) in [(i32::MIN, 11), (16, 11), (17, 22), (i32::MAX, 22)] {
            assert_eq!(main.call(&mut store, x).unwrap(), result);
        }
    }

    #[test]
    fn comparison_keeps_snapshot_before_mutating_rhs() {
        let program = lower(
            "fn bump(x: share i32) -> i32 { x = x + 1; x }
             fn main() -> i32 { var x: i32 = 41; if x < bump(x.share()) { x } else { 0 } }",
        );
        let exports = BTreeMap::from([("main".into(), FunctionId(1))]);
        let wasm = compile(&program, &exports).unwrap();
        let (mut store, instance) = instance(&wasm);
        let main = instance.get_typed_func::<(), i32>(&store, "main").unwrap();
        assert_eq!(main.call(&mut store, ()).unwrap(), 42);
    }

    #[test]
    fn dense_dispatch_executes_all_arms_and_separates_cache_entries() {
        let program = lower(
            "type State [ Start, Waiting, Ready, Closed, Cancelled ]
             fn main(x: i32) -> i32 {
                 let state := if x == 0 { State::Start } else if x == 1 { State::Waiting }
                              else if x == 2 { State::Ready } else if x == 3 { State::Closed } else { State::Cancelled };
                 match state {
                     State::Start => 11, State::Waiting => 22,
                     State::Ready => 33, State::Closed => 44, State::Cancelled => 55,
                 }
             }",
        );
        let exports = BTreeMap::from([("main".into(), FunctionId(0))]);
        let options = CompileOptions::default();
        let mut cache = BodyCache::default();
        let compile = |optimized, cache: &mut BodyCache| {
            let emit = if optimized {
                compile_core_optimized
            } else {
                compile_core_cached
            };
            emit(
                &program,
                Output::Library(&exports),
                &options,
                ExportAbi::Bare,
                Some(cache),
            )
            .unwrap()
            .bytes
        };
        let original = compile(false, &mut cache);
        let optimized = compile(true, &mut cache);
        assert_eq!(cache.hits(), 0);
        assert_eq!(compile(true, &mut cache), optimized);
        assert_eq!(cache.hits(), 1);
        assert_eq!(compile(false, &mut cache), original);
        assert_eq!(cache.hits(), 0);
        let tables = |bytes: &[u8]| {
            let mut count = 0;
            for payload in wasmparser::Parser::new(0).parse_all(bytes) {
                if let wasmparser::Payload::CodeSectionEntry(body) = payload.unwrap() {
                    for op in body.get_operators_reader().unwrap() {
                        if matches!(op.unwrap(), wasmparser::Operator::BrTable { .. }) {
                            count += 1;
                        }
                    }
                }
            }
            count
        };
        assert_eq!(tables(&optimized), tables(&original) + 1);
        for bytes in [original, optimized] {
            let (mut store, instance) = instance(&bytes);
            let main = instance.get_typed_func::<i32, i32>(&store, "main").unwrap();
            for (x, result) in [(0, 11), (1, 22), (2, 33), (3, 44), (4, 55)] {
                assert_eq!(main.call(&mut store, x).unwrap(), result);
            }
        }
    }

    fn sp(store: &Store<()>, instance: wasmi::Instance) -> i32 {
        instance
            .get_global(store, "__test_sp")
            .unwrap()
            .get(store)
            .i32()
            .unwrap()
    }

    // Count actual blocks, including reusable capacity retained by the
    // allocator. Duplicate links or links into payloads are corruption.
    fn heap_counts(
        store: &Store<()>,
        instance: wasmi::Instance,
        start: usize,
    ) -> (usize, usize, usize) {
        let global = |name| {
            instance
                .get_global(store, name)
                .unwrap()
                .get(store)
                .i32()
                .unwrap() as usize
        };
        let memory = instance.get_memory(store, "__test_memory").unwrap();
        let data = memory.data(store);
        let word = |at| u32::from_le_bytes(data[at..at + 4].try_into().unwrap()) as usize;
        let mut blocks = std::collections::BTreeSet::new();
        let end = global("__test_cursor");
        let mut cursor = start;
        while cursor < end {
            blocks.insert(cursor);
            cursor += string_heap::HEADER_BYTES as usize + word(cursor);
        }
        assert_eq!(cursor, end);
        let retained = blocks.len();
        let table = global("__test_classes");
        let heads = (8..string_heap::TABLE_BYTES as usize)
            .step_by(4)
            .map(|offset| word(table + offset));
        for mut head in heads.chain([global("__test_large")]) {
            while head != 0 {
                assert!(blocks.remove(&head), "invalid free block {head}");
                head = word(head + string_heap::NEXT_OFFSET as usize);
            }
        }
        (blocks.len(), retained, data.len() / 65536)
    }

    fn observed_instance(
        program: &Program,
        fixed: Option<u32>,
    ) -> (Store<()>, wasmi::Instance, usize) {
        validate_input(program).unwrap();
        let entry = program
            .functions
            .iter()
            .position(|f| f.path.name == "main")
            .unwrap();
        let exports = BTreeMap::from([("main".into(), FunctionId(entry as u32))]);
        let layouts = struct_layouts(&program.types).unwrap();
        let sizes: Vec<_> = program
            .functions
            .iter()
            .map(|function| {
                FrameLayout::for_function_in(&program.types, &layouts, function, DEFAULT_STACK_SIZE)
                    .unwrap()
                    .size
            })
            .collect();
        let (wasm, _) = module_encode::encode_frames_traced(
            program,
            &exports,
            &sizes,
            layouts,
            true,
            false,
            DEFAULT_STACK_SIZE,
            None,
            Vec::new(),
            &[],
            &program.heap_strings(),
            false,
            fixed,
            Emission::Baseline,
            None,
        )
        .unwrap();
        let (store, instance) = instance(&wasm);
        let start = instance
            .get_global(&store, "__test_cursor")
            .unwrap()
            .get(&store)
            .i32()
            .unwrap() as usize;
        (store, instance, start)
    }

    #[test]
    fn replacing_a_shared_owner_releases_its_previous_contents() {
        let program = lower(
            r#"use alloc::Box;
            use alloc::List;
            fn reset_words(words: share List<string>) { words = []; }
            fn reset_box(cell: share Box<string>) {
                let fresh := "ri".concat("ght");
                cell = Box(fresh);
            }
            fn reset_array(row: share array<string, 1>) { row = ["next!"]; }
            fn main(mode: i32) -> i32 {
                let old := "le".concat("ft");
                if mode == 0 || mode == 3 {
                    var words: List<string> = [];
                    words.push(old);
                    if mode == 0 { reset_words(words.share()); }
                    else {
                        var handle := words.share();
                        handle = [];
                    }
                    return words.len() as i32;
                }
                if mode == 1 || mode == 4 {
                    var cell := Box(old);
                    if mode == 1 { reset_box(cell.share()); }
                    else {
                        var handle := cell.share();
                        let fresh := "ri".concat("ght");
                        handle = Box(fresh);
                    }
                    return cell.len() as i32;
                }
                var row := [old];
                if mode == 2 { reset_array(row.share()); }
                else {
                    var handle := row.share();
                    handle = ["next!"];
                }
                row[0].len() as i32
            }"#,
        );
        for fixed in [Some(1), None] {
            let (mut store, instance, start) = observed_instance(&program, fixed);
            let main = instance.get_typed_func::<i32, i32>(&store, "main").unwrap();
            for (mode, expected) in [(0, 0), (1, 5), (2, 5), (3, 0), (4, 5), (5, 5)] {
                assert_eq!(main.call(&mut store, mode).unwrap(), expected);
                assert_eq!(heap_counts(&store, instance, start).0, 0, "mode {mode}");
            }
        }
    }

    #[test]
    fn clearing_an_empty_recursive_list_needs_no_allocator_or_release_walk() {
        let program = lower(
            "use alloc::List;
             type Node { children: List<Node> }
             fn main() -> i32 {
                 var nodes: List<Node> = [];
                 nodes.clear();
                 nodes.len() as i32 + 42
             }",
        );
        let exports = BTreeMap::from([("main".into(), FunctionId(0))]);
        let wasm = compile(&program, &exports).unwrap();
        let (mut store, instance) = instance(&wasm);
        let main = instance.get_typed_func::<(), i32>(&store, "main").unwrap();
        assert_eq!(main.call(&mut store, ()).unwrap(), 42);
    }

    #[test]
    fn discarded_fresh_owners_release_without_moving_named_block_tails() {
        let program = lower(
            r#"use alloc::Box;
            use alloc::List;
            type Row { text: string }
            fn main() -> i32 {
                let row := Row { text: "ab".concat("!") };
                let kept := Box(39);
                { kept };
                (Box(2), 1);
                ("a".concat("b"), 2);
                { (Box(1), 3) };
                let words: List<string> = ["a".concat("b")];
                (words, 4);
                unbox(kept) + row.text.len() as i32
            }"#,
        );
        for fixed in [Some(1), None] {
            let (mut store, instance, start) = observed_instance(&program, fixed);
            let main = instance.get_typed_func::<(), i32>(&store, "main").unwrap();
            for _ in 0..32 {
                assert_eq!(main.call(&mut store, ()).unwrap(), 42);
                assert_eq!(heap_counts(&store, instance, start).0, 0);
            }
        }
    }

    #[test]
    fn fresh_owners_survive_refused_growth_until_the_option_drops() {
        for (definition, item, initial) in [
            (
                "type Order { note: string }",
                "Order { note }",
                r#"Order { note: "old" }"#,
            ),
            (
                "type Order [ Note(string) ]",
                "Order::Note(note)",
                r#"Order::Note("old")"#,
            ),
        ] {
            let program = lower(&format!(
                r#"use alloc::List;
                {definition}
                fn pending(n: u32, orders: share List<Order>, note: string) -> bool {{
                    if n == 0 {{
                        let result := orders.try_push({item});
                        return result.is_none();
                    }}
                    var block: List<u8> = [];
                    block.try_reserve(n);
                    let before := block.capacity();
                    let success := pending(n / 2, orders.share(), note);
                    assert(block.capacity() == before);
                    success
                }}
                fn main() -> i32 {{
                    var items: List<Order> = [];
                    items.reserve(8);
                    let capacity := items.capacity();
                    loop k in 0..capacity {{ items.push({initial}); }}
                    let note := "st".concat("aged");
                    assert(!pending(32768, items.share(), note));
                    assert(items.len() == capacity);
                    42
                }}"#
            ));
            let (mut store, instance, start) = observed_instance(&program, Some(1));
            let main = instance.get_typed_func::<(), i32>(&store, "main").unwrap();
            for _ in 0..8 {
                assert_eq!(main.call(&mut store, ()).unwrap(), 42);
                assert_eq!(heap_counts(&store, instance, start).0, 0);
            }
        }
    }

    #[test]
    fn repeated_list_children_do_not_duplicate_whole_cleanup_subtrees() {
        fn bytes(depth: usize) -> usize {
            let mut source = String::from("use alloc::List; type N0 { s: string }\n");
            for i in 1..=depth {
                let child = i - 1;
                source.push_str(&format!(
                    "type N{i} {{ a: List<N{child}>, b: List<N{child}> }}\n"
                ));
            }
            source.push_str(&format!(
                "fn main() -> i32 {{ let t := N{depth} {{ a: [], b: [] }}; t.a.len() as i32 + 42 }}"
            ));
            let program = lower(&source);
            let exports = BTreeMap::from([("main".into(), FunctionId(0))]);
            let wasm = compile(&program, &exports).unwrap();
            wasmparser::validate(&wasm).unwrap();
            wasm.len()
        }
        // Before sharing, two more levels quadrupled the generated code.
        let small = bytes(12);
        let large = bytes(14);
        assert!(large < 2 * small, "{small} -> {large}");
        assert!(large < 16 * 1024, "{large}");
    }

    #[test]
    fn shared_cleanup_calls_clear_moves_and_release_each_live_child() {
        // The enum edges are inline. List edges reach the same subgraph
        // through heap blocks and use the iterative worklist.
        for lists in [false, true] {
            let mut source = String::from("use alloc::List; type N0 { s: string }\n");
            let mut body = String::from(
                r#"fn main() -> i32 {
                    let text := "xy".concat("z");
                    let item0 := N0 { s: text };
                "#,
            );
            for i in 1..=9 {
                let child = i - 1;
                if lists {
                    source.push_str(&format!(
                        "type N{i} {{ a: List<N{child}>, b: List<N{child}> }}\n"
                    ));
                    body.push_str(&format!(
                        "let list{i}: List<N{child}> = [item{child}];
                         let item{i} := N{i} {{ a: list{i}, b: [] }};\n"
                    ));
                } else {
                    source.push_str(&format!("type N{i} [ Left(N{child}), Right(N{child}) ]\n"));
                    let side = if i % 2 == 0 { "Left" } else { "Right" };
                    body.push_str(&format!("let item{i} := N{i}::{side}(item{child});\n"));
                }
            }
            source.push_str(&body);
            source.push_str("42 }");
            let program = lower(&source);
            for fixed in [Some(1), None] {
                let (mut store, instance, start) = observed_instance(&program, fixed);
                let main = instance.get_typed_func::<(), i32>(&store, "main").unwrap();
                for _ in 0..8 {
                    assert_eq!(main.call(&mut store, ()).unwrap(), 42);
                    let counts = heap_counts(&store, instance, start);
                    assert_eq!(counts.0, 0);
                    assert!(counts.1 >= if lists { 10 } else { 1 });
                }
            }
        }
    }

    #[test]
    fn mixed_array_owners_leave_no_live_blocks_across_moves_and_early_returns() {
        let program = lower(
            r#"use alloc::Box;
            use alloc::List;
            type Mixed {
                head: array<u32, 2>,
                none: array<Box<string>, 0>,
                rows: array<(string, string), 1>,
                words: List<string>,
                refs: array<Box<string>, 2>,
            }
            type Batch { rows: array<Mixed, 1> }
            fn read(batch: Batch, mode: i32) -> i32 {
                if mode == 1 { return batch.rows[0].refs[0].len() as i32; }
                let row := batch.rows[0].head[0];
                batch.rows[0].rows[row].0.len() as i32 + batch.rows[0].words[0].len() as i32
            }
            fn main(mode: i32) -> i32 {
                let a := "a".concat("a");
                let b := "b".concat("b");
                let line := (a, b);
                let lines := [line];
                var words: List<string> = [];
                let word := "hello".concat("!");
                words.push(word);
                let left := "le".concat("ft");
                let right := "ri".concat("ght");
                let one := Box(left);
                let two := Box(right);
                let refs := [one, two];
                let entry := Mixed {
                    words: words,
                    rows: lines,
                    refs: refs,
                    head: { if mode == 0 { return 7; } [0; 2] },
                    none: [],
                };
                let rows := [entry];
                let batch := Batch { rows: rows };
                read(batch, mode)
            }"#,
        );
        for fixed in [Some(1), None] {
            let (mut store, instance, start) = observed_instance(&program, fixed);
            let main = instance.get_typed_func::<i32, i32>(&store, "main").unwrap();
            let mut warm = None;
            for _ in 0..32 {
                for (mode, expected) in [(0, 7), (1, 4), (2, 8)] {
                    assert_eq!(main.call(&mut store, mode).unwrap(), expected);
                    assert_eq!(sp(&store, instance), FRAME_START as i32);
                    let counts = heap_counts(&store, instance, start);
                    assert_eq!(counts.0, 0);
                    assert!(counts.1 >= 8);
                    assert_eq!(counts, *warm.get_or_insert(counts));
                }
            }
        }
    }

    #[test]
    fn repeated_calls_release_all_blocks_after_success_refusal_and_early_return() {
        let program = lower(
            r#"use alloc::List;
            fn main(mode: i32) -> i32 {
                var words: List<string> = [];
                let word := "hello".concat("!");
                words.push(word);
                if mode == 3 {
                    // Exercise spare capacity, relocation with live neighbors,
                    // removal and early return with nested owners still live.
                    loop i in 0u32..16u32 {
                        let next := "next".concat("!");
                        words.push(next);
                    }
                    let first := words.remove(0);
                    words.push(first);
                    if words.try_reserve(4294967295) { return 0; }
                    return words.len() as i32;
                }
                if mode == 0 { return 7; }
                var scratch: List<u32> = [];
                scratch.push(42);
                if mode == 1 {
                    if scratch.try_reserve(4294967295) { return 0; }
                    return scratch[0] as i32;
                }
                if scratch.try_reserve(32768) { return 9; }
                words.clear();
                11
            }"#,
        );
        for fixed in [Some(1), None] {
            let (mut store, instance, start) = observed_instance(&program, fixed);
            let main = instance.get_typed_func::<i32, i32>(&store, "main").unwrap();
            let initial = heap_counts(&store, instance, start);
            let mut warm = None;
            for round in 0..259 {
                for (mode, expected) in [
                    (0, 7),
                    (1, 42),
                    (2, if fixed.is_some() { 11 } else { 9 }),
                    (3, 17),
                ] {
                    assert_eq!(main.call(&mut store, mode).unwrap(), expected);
                    let counts = heap_counts(&store, instance, start);
                    assert_eq!(counts.0, 0);
                    assert!(counts.1 > 0);
                    if round >= 3 {
                        assert_eq!(counts, *warm.get_or_insert(counts));
                    }
                }
            }
            let counts = warm.unwrap();
            assert_eq!(counts.2 > initial.2, fixed.is_none());
            println!("fixed={fixed:?} initial={initial:?} warm={counts:?}");
        }
    }

    fn recursive_program() -> Program {
        lower(
            "fn recurse(n: i32) -> i32 { if n == 0 { return 42; } recurse(n - 1) } fn main() -> i32 { recurse(3) }",
        )
    }

    #[test]
    fn training_counts_recursive_entries_without_changing_normal_exports() {
        let program = recursive_program();
        let options = CompileOptions::default();
        let trained = compile_training(&program, FunctionId(1), &options).unwrap();
        let (mut store, trained) = instance(&trained.bytes);
        let main = trained.get_typed_func::<(), i32>(&store, "main").unwrap();
        assert_eq!(main.call(&mut store, ()).unwrap(), 42);
        let plain = compile_application_traced(&program, FunctionId(1), &options).unwrap();
        let (plain_store, plain) = instance(&plain.bytes);
        for (id, expected) in [(0, 4), (1, 1)] {
            let name = training_counter(FunctionId(id));
            let counter = trained.get_global(&store, &name).unwrap();
            assert_eq!(counter.get(&store).i64(), Some(expected));
            assert!(plain.get_global(&plain_store, &name).is_none());
        }
    }

    #[test]
    fn nested_recursive_and_early_returns_restore_each_activation() {
        let program = recursive_program();
        let exports = BTreeMap::from([("main".into(), FunctionId(1))]);
        let wasm =
            encode_with_frame_sizes(&program, &exports, &[16, 32], DEFAULT_STACK_SIZE).unwrap();
        let (mut store, instance) = instance(&wasm);
        let main = instance.get_typed_func::<(), i32>(&store, "main").unwrap();
        for _ in 0..20 {
            assert_eq!(main.call(&mut store, ()).unwrap(), 42);
            assert_eq!(sp(&store, instance), FRAME_START as i32);
        }
        let memory = instance.get_memory(&store, "__test_memory").unwrap();
        let data = memory.data(&store);
        // Main and each recursive invocation retain separate base addresses.
        for base in [16usize, 48, 64, 80, 96] {
            assert_eq!(
                u32::from_le_bytes(data[base..base + 4].try_into().unwrap()),
                base as u32
            );
        }
    }

    #[test]
    fn exhaustion_traps_before_mutation_and_oversized_frames_do_not_wrap() {
        let program =
            lower("fn recurse(n: i32) -> i32 { if n == 0 { 7 } else { recurse(n - 1) } }");
        let exports = BTreeMap::from([("recurse".into(), FunctionId(0))]);
        let wasm = encode_with_frame_sizes(&program, &exports, &[32752], 65520).unwrap();
        let (mut store, instance) = instance(&wasm);
        let recurse = instance
            .get_typed_func::<i32, i32>(&store, "recurse")
            .unwrap();
        assert_eq!(recurse.call(&mut store, 1).unwrap(), 7);
        assert_eq!(sp(&store, instance), 16);
        assert!(recurse.call(&mut store, 2).is_err());
        // Two active frames remain after a trap; failed third entry changed nothing.
        assert_eq!(sp(&store, instance), 65520);
        for size in [65536, u32::MAX] {
            let bytes = encode_with_frame_sizes(&program, &exports, &[size], 65520).unwrap();
            let (mut store, instance) = self::instance(&bytes);
            let recurse = instance
                .get_typed_func::<i32, i32>(&store, "recurse")
                .unwrap();
            assert!(recurse.call(&mut store, 0).is_err());
            assert_eq!(sp(&store, instance), 16);
        }
    }

    #[test]
    fn unit_returns_restore_and_unselected_frames_emit_no_stack() {
        let program = lower("fn helper() { return; } fn main() { helper() }");
        let exports = BTreeMap::from([("main".into(), FunctionId(1))]);
        let bytes =
            encode_with_frame_sizes(&program, &exports, &[16, 16], DEFAULT_STACK_SIZE).unwrap();
        let (mut store, instance) = instance(&bytes);
        let main = instance.get_typed_func::<(), ()>(&store, "main").unwrap();
        for _ in 0..3 {
            main.call(&mut store, ()).unwrap();
            assert_eq!(sp(&store, instance), 16);
        }
        let no_roots =
            encode_with_frame_sizes(&program, &BTreeMap::new(), &[16, 16], DEFAULT_STACK_SIZE)
                .unwrap();
        assert!(!wasmparser::Parser::new(0)
            .parse_all(&no_roots)
            .any(|part| matches!(
                part.unwrap(),
                wasmparser::Payload::MemorySection(_) | wasmparser::Payload::GlobalSection(_)
            )));
    }

    #[test]
    fn zero_frame_output_is_identical_and_private_stack_is_unexported() {
        let program = lower("fn main() -> i32 { 42 }");
        let exports = BTreeMap::from([("main".into(), FunctionId(0))]);
        let normal = compile(&program, &exports).unwrap();
        assert_eq!(
            normal,
            encode_with_frame_sizes(&program, &exports, &[0], DEFAULT_STACK_SIZE).unwrap()
        );
        assert!(!wasmparser::Parser::new(0)
            .parse_all(&normal)
            .any(|part| matches!(
                part.unwrap(),
                wasmparser::Payload::MemorySection(_) | wasmparser::Payload::GlobalSection(_)
            )));
        let private = encode_frames(&program, &exports, &[16], false, DEFAULT_STACK_SIZE).unwrap();
        let (store, instance) = instance(&private);
        assert!(instance.get_memory(&store, "__test_memory").is_none());
        assert!(instance.get_global(&store, "__test_sp").is_none());
    }
}

#[cfg(test)]
mod struct_layout_tests {
    use super::*;
    use wasmi::{Engine, Linker, Module, Store};

    const MIXED: &str = "type M { a: u8, b: i64, c: bool, d: f32, e: i16 } \
        fn main() -> i32 { let m := M { e: -7, a: 200, d: 1.5, c: true, b: 5000000000 }; 1 }";

    fn lower(source: &str) -> Program {
        let parsed = memobits_syntax::parse(memobits_diagnostics::SourceId(0), source);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        memobits_analysis::lower_module(&parsed.module, "test", &["main".into()]).unwrap()
    }

    /// A box is one pointer word where a List is the 12-byte descriptor, in
    /// struct fields, enum payloads and arrays.
    #[test]
    fn a_box_occupies_one_pointer_word_where_a_list_occupies_a_descriptor() {
        let sizes = |source: &str| {
            let program = lower(source);
            struct_layouts(&program.types)
                .unwrap()
                .iter()
                .map(|layout| layout.size)
                .collect::<Vec<_>>()
        };
        let boxed = sizes(
            "use alloc::Box; type B { a: Box<i32>, n: i32 } type C [Some(Box<i64>), Nil] \
             type D { a: array<Box<i32>, 4> } fn main() {}",
        );
        let listed = sizes(
            "use alloc::List; type B { a: List<i32>, n: i32 } type C [Some(List<i64>), Nil] \
             type D { a: array<List<i32>, 4> } fn main() {}",
        );
        // B: 4 + 4 vs 12 + 4; C: tag + payload; D: 4 * 4 vs 4 * 12.
        assert_eq!(boxed[0], 8);
        assert_eq!(listed[0], 16);
        assert_eq!(boxed[1], 8);
        assert_eq!(listed[1], 16);
        assert_eq!(boxed[2], 16);
        assert_eq!(listed[2], 48);
        let (size, align) = type_layout(
            &|_| None,
            &Type::Box(Box::new(Type::Primitive(Primitive::I64))),
        )
        .unwrap();
        assert_eq!((size, align), (box_cell::SIZE, box_cell::ALIGN));
        assert_eq!(size, 4);
    }

    #[test]
    fn plain_and_empty_arrays_preserve_owner_offsets_and_checked_extents() {
        let program = lower(
            "use alloc::List; use alloc::Box;
             type Item { flags: array<u8, 3>, values: List<u32>, metadata: array<Box<string>, 0> }
             type Row { pad: u8, items: array<Item, 2>, stamp: i64 }
             type Empty { items: array<Item, 0> } fn main() {}",
        );
        let layouts = struct_layouts(&program.types).unwrap();
        assert_eq!(layouts[0].offsets, [0, 4, 16]);
        assert_eq!((layouts[0].size, layouts[0].align), (16, 4));
        assert_eq!(layouts[1].offsets, [0, 4, 40]);
        assert_eq!((layouts[1].size, layouts[1].align), (48, 8));
        assert!(layouts[0].is_owner_transport && layouts[1].is_owner_transport);
        assert!(!layouts[2].has_string_fields());
        assert_eq!((layouts[2].size, layouts[2].align), (0, 4));

        let huge = lower(
            "use alloc::List;
             type Item { flags: array<u8, 3>, values: List<u32> }
             type Rows { items: array<Item, 268435456> } fn main() {}",
        );
        let (error, span) = layout::located_layouts(&huge.types).unwrap_err();
        assert_eq!(error, LAYOUT_OVERFLOW);
        assert_eq!(span, huge.types[1].span);
    }

    #[test]
    fn fields_use_natural_alignment_in_declaration_order() {
        let program = lower(MIXED);
        let layouts = struct_layouts(&program.types).unwrap();
        assert_eq!(layouts.len(), 1);
        // a: u8 @0, b: i64 @8, c: Bool @16, d: f32 @20, e: i16 @24; size 32, align 8.
        assert_eq!(layouts[0].offsets, [0, 8, 16, 20, 24]);
        assert_eq!(layouts[0].size, 32);
        assert_eq!(layouts[0].align, 8);
        let small = lower("type S { a: u8, b: u16, c: u8 } fn main() {}");
        let layouts = struct_layouts(&small.types).unwrap();
        assert_eq!(layouts[0].offsets, [0, 2, 4]);
        assert_eq!(layouts[0].size, 6);
        assert_eq!(layouts[0].align, 2);
        let empty = lower("type U {} fn main() {}");
        let layouts = struct_layouts(&empty.types).unwrap();
        assert_eq!((layouts[0].size, layouts[0].align), (0, 1));
    }

    #[test]
    fn nested_aggregates_are_laid_out_inline_with_their_own_alignment() {
        let program = lower(
            "type Q { a: u8, b: i64, f: f32, ok: bool } \
             type R { tag: u8, q: Q, xs: array<Q, 2>, last: i16 } \
             type Z { e: array<Q, 0>, n: u8 } \
             type W { g: array<array<R, 2>, 3> } fn main() {}",
        );
        let layouts = struct_layouts(&program.types).unwrap();
        // Q: u8 @0, i64 @8, f32 @16, Bool @20; size 24, align 8.
        assert_eq!((layouts[0].size, layouts[0].align), (24, 8));
        assert_eq!(layouts[0].offsets, [0, 8, 16, 20]);
        // R: u8 @0, Q @8, [Q; 2] @32 (48 bytes), i16 @80; size 88, align 8.
        assert_eq!(layouts[1].offsets, [0, 8, 32, 80]);
        assert_eq!((layouts[1].size, layouts[1].align), (88, 8));
        assert_eq!(
            layouts[1].fields,
            [
                FieldStorage::Primitive(Primitive::U8),
                FieldStorage::Aggregate(24),
                FieldStorage::Aggregate(48),
                FieldStorage::Primitive(Primitive::I16)
            ]
        );
        // A zero-length array of structs is empty but keeps the element alignment.
        assert_eq!(layouts[2].offsets, [0, 0]);
        assert_eq!((layouts[2].size, layouts[2].align), (8, 8));
        // [[R; 2]; 3] is 3 * 2 * 88 bytes.
        assert_eq!(layouts[3].size, 528);
        // Overflow is reported, never wrapped.
        let huge = lower(
            "type P { x: i64 } type A { a: array<array<array<P, 65536>, 65536>, 65536> } fn main() {}",
        );
        assert!(struct_layouts(&huge.types).is_err());
    }

    #[test]
    fn construction_writes_each_field_at_its_offset() {
        let program = lower(MIXED);
        let exports = BTreeMap::from([("main".to_string(), FunctionId(0))]);
        let structs = struct_layouts(&program.types).unwrap();
        let frame = FrameLayout::for_function_in(
            &program.types,
            &structs,
            &program.functions[0],
            DEFAULT_STACK_SIZE,
        )
        .unwrap();
        assert!(std::ptr::eq(frame.structs, structs.as_slice()));
        let sizes = vec![frame.size];
        let wasm = encode_with_frame_sizes(&program, &exports, &sizes, DEFAULT_STACK_SIZE).unwrap();
        wasmparser::validate(&wasm).unwrap();
        let engine = Engine::default();
        let module = Module::new(&engine, &wasm[..]).unwrap();
        let mut store = Store::new(&engine, ());
        let instance = Linker::new(&engine)
            .instantiate_and_start(&mut store, &module)
            .unwrap();
        instance
            .get_typed_func::<(), i32>(&store, "main")
            .unwrap()
            .call(&mut store, ())
            .unwrap();
        let memory = instance.get_memory(&store, "__test_memory").unwrap();
        let bytes = &memory.data(&store)[FRAME_START as usize..FRAME_START as usize + 32];
        assert_eq!(bytes[0], 200);
        assert_eq!(
            i64::from_le_bytes(bytes[8..16].try_into().unwrap()),
            5_000_000_000
        );
        assert_eq!(bytes[16], 1);
        assert_eq!(f32::from_le_bytes(bytes[20..24].try_into().unwrap()), 1.5);
        assert_eq!(i16::from_le_bytes(bytes[24..26].try_into().unwrap()), -7);
        // Padding is untouched (still zero-initialised memory).
        assert!(bytes[1..8].iter().all(|&b| b == 0));
        assert!(bytes[17..20].iter().all(|&b| b == 0));
        assert!(bytes[26..32].iter().all(|&b| b == 0));
    }
}

#[cfg(test)]
mod enum_layout_tests {
    use super::*;
    use wasmi::{Engine, Linker, Module, Store};

    fn lower(source: &str) -> Program {
        let parsed = memobits_syntax::parse(memobits_diagnostics::SourceId(0), source);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        memobits_analysis::lower_module(&parsed.module, "test", &["main".into()]).unwrap()
    }

    fn layout_of(source: &str, name: &str) -> StructLayout {
        let program = lower(source);
        let layouts = struct_layouts(&program.types).unwrap();
        let index = program
            .types
            .iter()
            .position(|t| t.path.name == name)
            .unwrap();
        layouts[index].clone()
    }

    fn variants_of(layout: &StructLayout) -> &[VariantLayout] {
        &layout.enum_layout.as_ref().unwrap().variants
    }

    /// Test hook for the missing `match`: run `main` and return the first `len`
    /// bytes of the frame, where the first aggregate local's cell starts.
    fn frame_bytes(source: &str, len: usize) -> Vec<u8> {
        let program = lower(source);
        let exports = BTreeMap::from([("main".to_string(), FunctionId(0))]);
        let structs = struct_layouts(&program.types).unwrap();
        let sizes: Vec<u32> = program
            .functions
            .iter()
            .map(|f| {
                FrameLayout::for_function_in(&program.types, &structs, f, DEFAULT_STACK_SIZE)
                    .unwrap()
                    .size
            })
            .collect();
        let wasm = encode_with_frame_sizes(&program, &exports, &sizes, DEFAULT_STACK_SIZE).unwrap();
        wasmparser::validate(&wasm).unwrap();
        let engine = Engine::default();
        let module = Module::new(&engine, &wasm[..]).unwrap();
        let mut store = Store::new(&engine, ());
        let instance = Linker::new(&engine)
            .instantiate_and_start(&mut store, &module)
            .unwrap();
        instance
            .get_typed_func::<(), i32>(&store, "main")
            .unwrap()
            .call(&mut store, ())
            .unwrap();
        let memory = instance.get_memory(&store, "__test_memory").unwrap();
        memory.data(&store)[FRAME_START as usize..FRAME_START as usize + len].to_vec()
    }

    #[test]
    fn unit_only_enums_are_just_a_tag() {
        let layout = layout_of("type E [ A, B, C ] fn main() {}", "E");
        assert_eq!((layout.size, layout.align), (1, 1));
        assert_eq!(layout.enum_layout.as_ref().unwrap().tag_size, 1);
        assert!(variants_of(&layout).iter().all(|v| v.offsets.is_empty()));
    }

    #[test]
    fn tag_width_is_the_smallest_that_fits_the_variant_count() {
        let make = |count: usize| {
            let variants = (0..count)
                .map(|i| format!("V{i}"))
                .collect::<Vec<_>>()
                .join(", ");
            layout_of(&format!("type E [ {variants} ] fn main() {{}}"), "E")
        };
        for (count, tag, size) in [
            (1, 1, 1),
            (256, 1, 1),
            (257, 2, 2),
            (300, 2, 2),
            (65536, 2, 2),
        ] {
            let layout = make(count);
            assert_eq!(
                layout.enum_layout.as_ref().unwrap().tag_size,
                tag,
                "{count}"
            );
            assert_eq!((layout.size, layout.align), (size, size), "{count}");
        }
        assert_eq!(make(65537).enum_layout.unwrap().tag_size, 4);
    }

    #[test]
    fn payload_area_follows_the_tag_at_the_maximum_payload_alignment() {
        // tag @0; the widest payload alignment (i64) puts every payload at 8.
        let layout = layout_of("type M [ A(u8), B(u16), C(u8, i64), D ] fn main() {}", "M");
        let variants = variants_of(&layout);
        assert_eq!(variants[0].offsets, [8]);
        assert_eq!(variants[1].offsets, [8]);
        assert_eq!(variants[2].offsets, [8, 16]);
        assert!(variants[3].offsets.is_empty());
        assert_eq!((layout.size, layout.align), (24, 8));
        // A u16 payload starts at 2, not 1.
        let layout = layout_of("type U [ A(u16), B ] fn main() {}", "U");
        assert_eq!(variants_of(&layout)[0].offsets, [2]);
        assert_eq!((layout.size, layout.align), (4, 2));
        // Byte payloads pack right after the tag.
        let layout = layout_of("type T [ A(u8), B(u8, u8) ] fn main() {}", "T");
        assert_eq!(variants_of(&layout)[1].offsets, [1, 2]);
        assert_eq!((layout.size, layout.align), (3, 1));
        // A wide tag shares the area with a narrow payload: tag 2 bytes, u8 at 2.
        let variants = (0..300)
            .map(|i| {
                if i == 0 {
                    "V0(u8)".into()
                } else {
                    format!("V{i}")
                }
            })
            .collect::<Vec<String>>()
            .join(", ");
        let layout = layout_of(&format!("type W [ {variants} ] fn main() {{}}"), "W");
        assert_eq!(variants_of(&layout)[0].offsets, [2]);
        assert_eq!((layout.size, layout.align), (4, 2));
    }

    #[test]
    fn nested_aggregates_use_their_own_size_and_alignment() {
        let layout = layout_of(
            "type P { x: i32, y: i32 } type Shape [ Empty, Circle(f64), Rect(i32, i32), \
             Poly(P, array<u8, 3>) ] fn main() {}",
            "Shape",
        );
        let variants = variants_of(&layout);
        assert_eq!(variants[1].offsets, [8]);
        assert_eq!(variants[2].offsets, [8, 12]);
        assert_eq!(variants[3].offsets, [8, 16]);
        assert_eq!(
            variants[3].fields,
            [FieldStorage::Aggregate(8), FieldStorage::Aggregate(3)]
        );
        // Largest variant is Poly: 16 + 3 = 19, rounded to the alignment 8.
        assert_eq!((layout.size, layout.align), (24, 8));
        // An enum inside an enum, and an array of enums, stride by the enum size.
        let program =
            lower("type In [ X(i16), Y ] type Out [ A(In), B(array<In, 3>) ] fn main() {}");
        let layouts = struct_layouts(&program.types).unwrap();
        assert_eq!((layouts[0].size, layouts[0].align), (4, 2));
        assert_eq!(
            layouts[1].enum_layout.as_ref().unwrap().variants[1].offsets,
            [2]
        );
        assert_eq!((layouts[1].size, layouts[1].align), (14, 2));
    }

    #[test]
    fn layout_arithmetic_is_checked() {
        let program =
            lower("type Huge [ A(array<array<array<i64, 65536>, 65536>, 65536>) ] fn main() {}");
        assert!(struct_layouts(&program.types).is_err());
    }

    #[test]
    fn construction_writes_the_tag_and_the_payload_at_their_offsets() {
        let bytes = frame_bytes(
            "type Shape [ Empty, Circle(f64), Rect(i32, i32) ] \
             fn main() -> i32 { let s := Shape::Rect(7, -9); 1 }",
            16,
        );
        assert_eq!(bytes[0], 2);
        assert_eq!(i32::from_le_bytes(bytes[8..12].try_into().unwrap()), 7);
        assert_eq!(i32::from_le_bytes(bytes[12..16].try_into().unwrap()), -9);
        let bytes = frame_bytes(
            "type Shape [ Empty, Circle(f64), Rect(i32, i32) ] \
             fn main() -> i32 { let s := Shape::Circle(1.5); 1 }",
            16,
        );
        assert_eq!(bytes[0], 1);
        assert_eq!(f64::from_le_bytes(bytes[8..16].try_into().unwrap()), 1.5);
        let bytes = frame_bytes(
            "type Shape [ Empty, Circle(f64) ] fn main() -> i32 { let s := Shape::Empty; 1 }",
            1,
        );
        assert_eq!(bytes[0], 0);
    }

    #[test]
    fn a_300_variant_enum_stores_a_u16_tag() {
        let variants = (0..300)
            .map(|i| format!("V{i}"))
            .collect::<Vec<_>>()
            .join(", ");
        let bytes = frame_bytes(
            &format!("type Big [ {variants} ] fn main() -> i32 {{ let b := Big::V299; 1 }}"),
            2,
        );
        assert_eq!(u16::from_le_bytes(bytes[0..2].try_into().unwrap()), 299);
    }

    #[test]
    fn nested_payloads_land_inside_the_outer_payload_area() {
        // `In` is 4 bytes (tag @0, i16 @2, align 2); `Out` stores that cell at
        // its own payload offset 2.
        let bytes = frame_bytes(
            "type In [ X(i16), Y ] type Out [ A(In), B(u8) ] \
             fn main() -> i32 { let o := Out::A(In::X(1234)); 1 }",
            8,
        );
        // Out: tag A = 0 @0, In @2 (size 4, align 2): In tag X = 0 @2, i16 @4.
        assert_eq!(bytes[0], 0);
        assert_eq!(bytes[2], 0);
        assert_eq!(i16::from_le_bytes(bytes[4..6].try_into().unwrap()), 1234);
    }
}
