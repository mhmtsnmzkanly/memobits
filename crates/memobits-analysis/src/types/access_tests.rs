use super::*;
use memobits_diagnostics::SourceId;
use memobits_syntax::{parse, StatementKind};

#[test]
fn share_fn_reassignment_summary_ignores_shadowed_bindings() {
    let parsed = parse(
        SourceId(0),
        "fn target(f: share fn() -> i32, next: fn() -> i32) { { var f := next; f = next; } }",
    );
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let ItemKind::Function { body, .. } = &parsed.module.items[0].kind else {
        panic!("expected function")
    };
    assert!(!parameter_cell_is_reassigned(body, "f"));
}

#[test]
fn generic_receiver_specialization_distinguishes_declaring_packages() {
    let parsed = parse(
        SourceId(0),
        "type Wrap<T> { value: T } extend { fn size(borrow self) -> i32 { 1 } } fn use_wrap(value: Wrap<i32>) {}",
    );
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let (table, diagnostics) = TypeTable::build(&[("main", &parsed.module)], HashMap::new());
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    let (target, generic_parameters, methods, span) = parsed
        .module
        .items
        .iter()
        .find_map(|item| match &item.kind {
            ItemKind::InherentExtension {
                target,
                generic_parameters,
                methods,
                ..
            } => Some((target, generic_parameters, methods, item.span)),
            _ => None,
        })
        .unwrap();
    let receiver_type = parsed
        .module
        .items
        .iter()
        .find_map(|item| match &item.kind {
            ItemKind::Function { parameters, .. } => Some(&parameters[0].ty),
            _ => None,
        })
        .unwrap();
    let receiver = table.resolve("main", receiver_type).unwrap();
    let method = &methods[0];
    let candidate = |package: &str| ExtensionCandidate {
        constructor: None,
        identity: ExtensionIdentity {
            package: package.into(),
            module: "main".into(),
            span,
        },
        module: "main".into(),
        span,
        visible: true,
        local: true,
        target: Ty::Error,
        interface: None,
        associated_types: HashMap::new(),
        methods: HashMap::from([(
            method.name.clone(),
            (
                method.receiver,
                Vec::new(),
                Ty::Error,
                method.span,
                FunctionId(0),
            ),
        )])
        .into(),
        public_methods: HashSet::new(),
        generic_target: Some(target.clone()),
        generic_parameters: generic_parameters.clone(),
        generic_methods: methods.clone().into(),
        declaration_imports: Default::default(),
        substitution: HashMap::new(),
        const_substitution: HashMap::new(),
        evidence: Vec::new(),
    };
    let mut c = checker();
    c.table = Rc::new(table);
    c.specialization_registry = Some(Rc::new(RefCell::new(SpecializationRegistry::default())));
    let first = candidate("package-a");
    let second = candidate("package-b");
    let run = |c: &mut Checker, candidate: &ExtensionCandidate| {
        let specialized = c
            .specialize_inherent_candidate(candidate, &receiver)
            .unwrap();
        c.request_receiver_method(&specialized, method, specialized.methods[&method.name].4)
    };
    let id = run(&mut c, &first);
    assert_eq!(id, run(&mut c, &first));
    assert_ne!(id, run(&mut c, &second));
    assert_eq!(
        c.specialization_registry
            .unwrap()
            .borrow()
            .method_requests
            .len(),
        2
    );
}

#[test]
fn sparse_extension_scope_preserves_full_scan_order() {
    let manifest = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/guide");
    let project = Project::load(&manifest, None).unwrap();
    let compilation = memobits_project::PackageGraph::load(project)
        .unwrap()
        .compilation();
    let mut resolution =
        memobits_resolve::resolve_packages(&compilation, memobits_resolve::Target::Test);
    assert!(resolution.diagnostics.is_empty());
    let owners = extension_declarations(&resolution)
        .by_module
        .keys()
        .map(|s| s.to_string())
        .collect::<BTreeSet<_>>();
    let mut owners = owners.iter();
    let caller = owners.next().unwrap().as_str();
    let direct = owners.next().unwrap();
    let indirect = owners.next().unwrap();
    resolution.module_imports.insert(
        caller.into(),
        BTreeSet::from([caller.into(), direct.clone()]),
    );
    resolution
        .module_imports
        .insert(direct.clone(), BTreeSet::from([indirect.clone()]));
    let index = extension_declarations(&resolution);
    let actual: Vec<_> = index
        .scoped(caller, &resolution)
        .map(|d| d.item.span)
        .collect();
    let expected: Vec<_> = index
        .ordered
        .iter()
        .filter(|d| d.module == caller || resolution.inherent_scope(caller, d.module))
        .map(|d| d.item.span)
        .collect();
    assert!(actual.len() < index.ordered.len());
    assert_eq!(actual, expected);
}

#[test]
fn resolver_candidates_keep_package_in_method_lookup() {
    let manifest = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/guide");
    let project = Project::load(&manifest, None).unwrap();
    let compilation = memobits_project::PackageGraph::load(project)
        .unwrap()
        .compilation();
    let mut resolution =
        memobits_resolve::resolve_packages(&compilation, memobits_resolve::Target::Test);
    assert!(
        resolution.diagnostics.is_empty(),
        "{:?}",
        resolution.diagnostics
    );
    let table = Rc::new(TypeTable::empty());
    for (module, inherent) in [("generics", false), ("functions", true)] {
        let mut results = Vec::new();
        for (package, function) in [("package-a", FunctionId(41)), ("package-b", FunctionId(42))] {
            // Model the same module and span in two distinct source packages.
            resolution
                .module_packages
                .insert(module.into(), package.into());
            let declarations: Vec<_> = if inherent {
                resolution
                    .all_inherent_extension_candidates()
                    .into_iter()
                    .filter(|c| c.module == module)
                    .map(|c| (c.module, c.span, c.methods))
                    .collect()
            } else {
                resolution
                    .all_extension_candidates()
                    .into_iter()
                    .filter(|c| c.module == module)
                    .map(|c| (c.module, c.span, c.methods))
                    .collect()
            };
            let (name, span, methods) = declarations
                .into_iter()
                .find(|(_, _, m)| !m.is_empty())
                .unwrap();
            let identity = ExtensionIdentity {
                package: package.into(),
                module: name,
                span,
            };
            let method = methods[0].name.clone();
            let ids = HashMap::from([((identity.clone(), method.clone()), function)]);
            let index = extension_declarations(&resolution);
            let candidates = extension_candidates_for(
                module,
                &compilation.project,
                &resolution,
                &table,
                &ids,
                &index,
            );
            let found = candidates.iter().find(|c| c.identity == identity).unwrap();
            assert_eq!(found.methods[&method].4, function);
            let again = extension_candidates_for(
                module,
                &compilation.project,
                &resolution,
                &table,
                &ids,
                &index,
            );
            let next = again.iter().find(|c| c.identity == identity).unwrap();
            assert!(Rc::ptr_eq(&found.methods, &next.methods));
            results.push(found.identity.clone());
        }
        assert_eq!(results[0].module, results[1].module);
        assert_eq!(results[0].span, results[1].span);
        assert_ne!(results[0], results[1]);
    }
}

#[test]
fn generic_parameter_inference_uses_semantic_types_and_rejects_conflicts() {
    let parameter = Type {
        span: Span {
            source: SourceId(0),
            start: 0,
            end: 1,
        },
        path: vec!["T".to_owned()],
        arguments: Vec::new(),
    };
    let generics = HashSet::from(["T".to_owned()]);
    let mut substitutions = HashMap::new();
    assert!(infer_direct_type_parameter(
        &generics,
        &parameter,
        &Ty::Primitive("i32"),
        &mut substitutions,
    )
    .is_ok());
    assert_eq!(substitutions.get("T"), Some(&Ty::Primitive("i32")));
    assert!(infer_direct_type_parameter(
        &generics,
        &parameter,
        &Ty::Primitive("u32"),
        &mut substitutions,
    )
    .is_err());
    assert!(
        infer_direct_type_parameter(&generics, &parameter, &Ty::Error, &mut HashMap::new(),)
            .is_err()
    );
}

#[test]
fn generic_body_type_resolution_uses_concrete_semantic_substitutions() {
    let parameter = Type {
        span: Span {
            source: SourceId(0),
            start: 0,
            end: 1,
        },
        path: vec!["T".to_owned()],
        arguments: Vec::new(),
    };
    let mut checker = checker();
    checker
        .generic_types
        .insert("T".to_owned(), Ty::Primitive("u32"));
    assert_eq!(checker.type_path(&parameter), Ty::Primitive("u32"));
    assert!(checker.diagnostics.is_empty());
}

#[test]
fn internal_function_types_preserve_non_owned_access_metadata() {
    let ty = Ty::Function(
        vec![FunctionParameter {
            access: IrAccess::Share,
            reassignable: false,
            ty: I32,
        }],
        Box::new(UNIT.clone()),
        false,
        None,
    );
    let Some(IrType::Function(signature)) = ir_scalar_function(&ty) else {
        panic!("function type should lower");
    };
    assert_eq!(signature.parameters[0].access, IrAccess::Share);
}

#[test]
fn reference_conversions_keep_ir_type_and_origin_separate() {
    let parsed = parse(
        SourceId(0),
        "fn f(var owner: i32) { let view := owner.borrow(); }",
    );
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let ItemKind::Function { body, .. } = &parsed.module.items[0].kind else {
        panic!("expected function")
    };
    let StatementKind::Binding { value, .. } = &body.statements[0].kind else {
        panic!("expected reference binding")
    };

    let mut checker = checker();
    checker.scopes.push(HashMap::from([(
        "owner".to_owned(),
        Binding {
            closure: None,
            ty: I32,
            mutable: true,
            access: IrAccess::Owned,
            id: Some(LocalId(0)),
            origin: 42,
        },
    )]));
    let ty = checker.expr(value, None);
    assert!(matches!(
        &ty,
        Ty::Reference {
            access: IrAccess::Borrow,
            inner,
            origin: ReferenceOrigin::Binding(42),
        } if inner.as_ref() == &I32
    ));
    assert!(checker.diagnostics.is_empty(), "{:?}", checker.diagnostics);
    assert!(matches!(
        ir_type(&ty),
        Some(IrType::Reference {
            access: IrAccess::Borrow,
            inner,
        }) if *inner == IrType::Primitive(Primitive::I32)
    ));

    let another_owner = Ty::Reference {
        access: IrAccess::Borrow,
        inner: Box::new(I32),
        origin: ReferenceOrigin::Binding(7),
    };
    assert!(compatible(&ty, &another_owner));
}

#[test]
fn share_conversion_checks_mutability_and_conversion_arity() {
    let immutable = parse(SourceId(1), "fn f(owner: i32) { let r := owner.share(); }");
    let immutable_diagnostics = check_types(&immutable.module);
    assert!(immutable_diagnostics.iter().any(|diagnostic| {
        diagnostic.code.to_string() == "TE017"
            && diagnostic
                .message
                .contains("requires a mutable local owner")
    }));

    let wrong_arity = parse(
        SourceId(2),
        "fn f(var owner: i32) { let r := owner.borrow(1); }",
    );
    let arity_diagnostics = check_types(&wrong_arity.module);
    assert!(arity_diagnostics.iter().any(|diagnostic| {
        diagnostic
            .message
            .contains("borrow() conversion takes no arguments")
    }));
}

#[test]
fn call_access_matching_distinguishes_borrow_and_share() {
    let parsed = parse(
        SourceId(3),
        "fn inspect(value: borrow i32) {} fn mutate(value: share i32) {} fn caller(var owner: i32) { inspect(owner.share()); mutate(owner.borrow()); }",
    );
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let diagnostics = check_types(&parsed.module);
    assert!(diagnostics.iter().any(|diagnostic| {
        diagnostic
            .message
            .contains("does not match the share parameter access")
    }));
    assert!(!diagnostics.iter().any(|diagnostic| {
        diagnostic
            .message
            .contains("does not match the borrow parameter access")
    }));
}

#[test]
fn share_parameter_mutation_is_not_parameter_rebinding() {
    let parsed = parse(
        SourceId(4),
        "fn increment(value: share i32) { value += 1; }",
    );
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let diagnostics = check_types(&parsed.module);
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    assert!(!diagnostics.iter().any(|diagnostic| {
        diagnostic
            .message
            .contains("cannot assign to immutable binding")
    }));
}

#[test]
fn primitive_reference_conversions_produce_typed_facts() {
    let parsed = parse(
        SourceId(5),
        "fn f(var owner: i32) -> i32 { let view := owner.borrow(); view + 1 }",
    );
    assert!(check_typed_module(&parsed.module).is_ok());
}
