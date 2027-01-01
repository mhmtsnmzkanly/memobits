//! Function values. A function value is two 32-bit words packed in one `i64`:
//! the low word is the slot in the module's function table (slot 0 is never
//! filled, so a zero or stale value traps), the high word is the environment
//! pointer: 0 for a function without captures, else the address of the
//! closure's environment record in its creator's frame (one 32-bit capture
//! address per captured place, in capture order). Packing keeps the value a
//! plain scalar everywhere (locals, struct fields, array and List elements,
//! enum payloads).
//!
//! Calling convention (every indirect call, one convention): the callee's
//! Wasm type is the declared parameters, then one `i32` environment pointer,
//! then (for an array/struct result) the hidden result pointer. Table entries
//! are thunks with that type: the thunk of a plain function drops the
//! environment and calls the function; the thunk of a closure loads one
//! capture address per capture from the environment and calls the lifted
//! closure function, whose own parameters are the declared ones followed by
//! one borrow/share reference per capture. Direct calls never see any of it.
//!
//! Before encoding, every function type in the program is erased to `u64`;
//! the signature of each indirect call is recorded on the side, keyed by the
//! call's output value, for `call_indirect`.
use super::*;
use memobits_ir::Signature;
use std::borrow::Cow;

/// The program with function types erased, plus the signature of each
/// indirect call (per function: output value to erased signature).
pub(super) struct Erased<'a> {
    pub(super) program: Cow<'a, Program>,
    // Empty for the borrowed program. Otherwise indexed by function ID,
    // with Wasm type indices assigned in output value order.
    pub(super) calls: Vec<BTreeMap<u32, Signature>>,
}

fn erase_type(ty: &Type) -> Type {
    match ty {
        Type::Function(_) => Type::Primitive(Primitive::U64),
        Type::List(element) => Type::List(Box::new(erase_type(element))),
        Type::Box(element) => Type::Box(Box::new(erase_type(element))),
        Type::Array { element, len } => Type::Array {
            element: Box::new(erase_type(element)),
            len: *len,
        },
        Type::Reference { access, inner } => Type::Reference {
            access: *access,
            inner: Box::new(erase_type(inner)),
        },
        other => other.clone(),
    }
}

pub(super) fn erase_signature(signature: &Signature) -> Signature {
    Signature {
        parameters: signature
            .parameters
            .iter()
            .map(|parameter| memobits_ir::ParameterType {
                access: parameter.access,
                ty: erase_type(&parameter.ty),
            })
            .collect(),
        result: Box::new(erase_type(&signature.result)),
        borrowed_result_source: signature.borrowed_result_source,
    }
}

pub(super) fn contains_function(program: &Program, ty: &Type) -> bool {
    match ty {
        Type::Function(_) => true,
        // The wrapper of an owned function type.
        Type::Struct(id) => program.types.get(id.0 as usize).is_some_and(|definition| {
            definition.path.module.as_slice() == ["\0tuple"]
                && definition.path.name.starts_with("fn(")
        }),
        Type::List(inner) | Type::Box(inner) | Type::Reference { inner, .. } => {
            contains_function(program, inner)
        }
        Type::Array { element, .. } => contains_function(program, element),
        _ => false,
    }
}

/// Whether a signature mentions a function value anywhere.
pub(super) fn signature_has_function(program: &Program, signature: &Signature) -> bool {
    signature
        .parameters
        .iter()
        .any(|parameter| contains_function(program, &parameter.ty))
        || contains_function(program, &signature.result)
}

// Scan every type position rewritten below. Nominal definitions are visited
// once, including unused ones. An indirect call also has a typed local or SSA
// callee, so the borrowed path always has empty call tables.
fn needs_erasure(program: &Program) -> bool {
    let contains = |ty: &Type| contains_function(program, ty);
    program.functions.iter().any(|function| {
        function.values.iter().any(contains)
            || function.locals.iter().any(|local| contains(&local.ty))
            || signature_has_function(program, &function.signature)
    }) || definitions_need_erasure(program)
}

fn definitions_need_erasure(program: &Program) -> bool {
    let contains = |ty: &Type| contains_function(program, ty);
    program
        .types
        .iter()
        .any(|definition| match &definition.kind {
            TypeDefKind::Struct { fields } => fields.iter().any(|field| contains(&field.ty)),
            TypeDefKind::Enum { variants } => variants
                .iter()
                .flat_map(|variant| &variant.payload)
                .any(contains),
        })
}

/// Layout and signature checks only inspect nominal definitions. Avoid cloning
/// the function bodies or building call tables on each editor revision.
pub(super) fn layout_types(program: &Program) -> Cow<'_, [TypeDef]> {
    let mut types = Cow::Borrowed(program.types.as_slice());
    if definitions_need_erasure(program) {
        erase_definitions(types.to_mut());
    }
    types
}

fn erase_definitions(types: &mut [TypeDef]) {
    for definition in types {
        match &mut definition.kind {
            TypeDefKind::Struct { fields } => {
                for field in fields {
                    field.ty = erase_type(&field.ty);
                }
            }
            TypeDefKind::Enum { variants } => {
                for variant in variants {
                    for ty in &mut variant.payload {
                        *ty = erase_type(ty);
                    }
                }
            }
        }
    }
}

pub(super) fn erase(program: &Program) -> Erased<'_> {
    if !needs_erasure(program) {
        return Erased {
            program: Cow::Borrowed(program),
            calls: Vec::new(),
        };
    }
    let mut erased = program.clone();
    erase_definitions(&mut erased.types);
    let mut calls = Vec::with_capacity(program.functions.len());
    for (original, function) in program.functions.iter().zip(&mut erased.functions) {
        let mut indirect = BTreeMap::new();
        for block in &original.blocks {
            for instruction in &block.instructions {
                let InstructionKind::Call { callee, .. } = &instruction.kind else {
                    continue;
                };
                if matches!(callee.source, Source::Function(_)) {
                    continue;
                }
                let ty = match callee.source {
                    Source::Local(local) => original.locals.get(local.0 as usize).map(|l| &l.ty),
                    Source::Value(value) => original.values.get(value.0 as usize),
                    Source::Function(_) => None,
                };
                if let (Some(Type::Function(signature)), Some(output)) = (ty, instruction.output) {
                    indirect.insert(output.0, erase_signature(signature));
                }
            }
        }
        calls.push(indirect);
        function.signature = erase_signature(&function.signature);
        for local in &mut function.locals {
            local.ty = erase_type(&local.ty);
        }
        for ty in &mut function.values {
            *ty = erase_type(ty);
        }
    }
    Erased {
        program: Cow::Owned(erased),
        calls,
    }
}

/// The signature of an indirect call or thunk: the declared signature plus the
/// trailing environment pointer.
pub(super) fn with_environment(signature: &Signature) -> Signature {
    let mut parameters = signature.parameters.clone();
    parameters.push(memobits_ir::ParameterType {
        access: memobits_ir::Access::Owned,
        ty: Type::Primitive(Primitive::U32),
    });
    Signature {
        parameters,
        result: signature.result.clone(),
        borrowed_result_source: signature.borrowed_result_source,
    }
}

/// The declared (value) signature of a function whose last `captures`
/// parameters are closure captures.
pub(super) fn value_signature(function: &Function, captures: usize) -> Signature {
    let declared = function.signature.parameters.len() - captures;
    Signature {
        parameters: function.signature.parameters[..declared].to_vec(),
        result: function.signature.result.clone(),
        borrowed_result_source: function
            .signature
            .borrowed_result_source
            .filter(|source| *source < declared),
    }
}

/// Capture count of each function used as a value (0 for a plain function).
pub(super) fn function_captures(
    program: &Program,
    reachable: &BTreeSet<u32>,
) -> BTreeMap<u32, usize> {
    let mut targets = BTreeMap::new();
    for id in reachable {
        for block in &program.functions[*id as usize].blocks {
            for instruction in &block.instructions {
                match &instruction.kind {
                    InstructionKind::Constant(Constant::Function(target)) => {
                        targets.insert(target.0, 0);
                    }
                    InstructionKind::ClosureNew {
                        function: target,
                        captures,
                    } => {
                        targets.insert(target.0, captures.len());
                    }
                    InstructionKind::ClosureOwned {
                        function: target,
                        enum_ty,
                        variant,
                        ..
                    } => {
                        let captures = match program.types.get(enum_ty.0 as usize).map(|t| &t.kind)
                        {
                            Some(TypeDefKind::Enum { variants }) => variants
                                .get(*variant as usize)
                                .map_or(0, |variant| variant.payload.len()),
                            _ => 0,
                        };
                        targets.insert(target.0, captures);
                    }
                    _ => {}
                }
            }
        }
    }
    targets
}

/// Table slot of each function used as a value (slot 0 stays empty).
pub(super) fn function_slots(program: &Program, reachable: &BTreeSet<u32>) -> BTreeMap<u32, u32> {
    function_captures(program, reachable)
        .into_keys()
        .enumerate()
        .map(|(index, id)| (id, index as u32 + 1))
        .collect()
}

/// The environment enum and variant of each function that is created as an
/// owned closure: its thunk finds the captures inside the heap environment.
pub(super) fn owned_environments(
    program: &Program,
    reachable: &BTreeSet<u32>,
) -> BTreeMap<u32, (u32, u32)> {
    let mut owned = BTreeMap::new();
    for id in reachable {
        for block in &program.functions[*id as usize].blocks {
            for instruction in &block.instructions {
                if let InstructionKind::ClosureOwned {
                    function: target,
                    enum_ty,
                    variant,
                    ..
                } = &instruction.kind
                {
                    owned.insert(target.0, (enum_ty.0, *variant));
                }
            }
        }
    }
    owned
}

// The erased representation uses an indirect-call side table, so it cannot
// be passed back to the typed validator. Verify its contract against the
// already validated input before encoding in verification builds.
#[cfg(debug_assertions)]
pub(super) fn verify_erasure(input: &Program, erased: &Erased<'_>) {
    // Check nominal definitions independently of the fast-path predicate.
    for definition in &erased.program.types {
        let unchanged = |ty: &Type| erase_type(ty) == *ty;
        match &definition.kind {
            TypeDefKind::Struct { fields } => {
                assert!(fields.iter().all(|field| unchanged(&field.ty)));
            }
            TypeDefKind::Enum { variants } => {
                assert!(variants
                    .iter()
                    .flat_map(|variant| &variant.payload)
                    .all(unchanged));
            }
        }
    }
    if matches!(erased.program, Cow::Borrowed(_)) {
        assert!(erased.calls.is_empty());
    } else {
        assert_eq!(input.functions.len(), erased.calls.len());
    }
    let empty = BTreeMap::new();
    assert_eq!(input.functions.len(), erased.program.functions.len());
    for (index, (before, after)) in input
        .functions
        .iter()
        .zip(&erased.program.functions)
        .enumerate()
    {
        let calls = erased.calls.get(index).unwrap_or(&empty);
        assert_eq!(before.blocks, after.blocks);
        assert_eq!(before.entry, after.entry);
        assert_eq!(before.span, after.span);
        assert_eq!(before.parameter_locals, after.parameter_locals);
        assert_eq!(erase_signature(&before.signature), after.signature);
        assert_eq!(before.locals.len(), after.locals.len());
        for (source, target) in before.locals.iter().zip(&after.locals) {
            assert_eq!(erase_type(&source.ty), target.ty);
            assert_eq!(source.span, target.span);
            assert_eq!(source.kind, target.kind);
        }
        assert!(before
            .values
            .iter()
            .map(erase_type)
            .eq(after.values.iter().cloned()));
        let mut count = 0;
        for inst in before.blocks.iter().flat_map(|b| &b.instructions) {
            let InstructionKind::Call { callee, .. } = &inst.kind else {
                continue;
            };
            let ty = match callee.source {
                Source::Function(_) => continue,
                Source::Local(id) => &before.locals[id.0 as usize].ty,
                Source::Value(id) => &before.values[id.0 as usize],
            };
            if let (Type::Function(sig), Some(id)) = (ty, inst.output) {
                assert_eq!(calls.get(&id.0), Some(&erase_signature(sig)));
                count += 1;
            }
        }
        assert_eq!(count, calls.len());
    }
}

#[test]
fn erasure_borrows_plain_ir_and_finds_nested_payloads() {
    use memobits_ir::{CanonicalType, VariantDef};
    let mut program = Program::default();
    program.types.push(TypeDef {
        path: CanonicalType {
            package: "test".into(),
            module: vec!["main".into()],
            name: "Event".into(),
        },
        span: Span {
            source: memobits_diagnostics::SourceId(0),
            start: 0,
            end: 1,
        },
        error_ancestry: None,
        entry_outcome: None,
        kind: TypeDefKind::Enum {
            variants: vec![VariantDef {
                name: "Item".into(),
                payload: vec![Type::Primitive(Primitive::U64)],
            }],
        },
    });
    assert!(std::ptr::eq(erase(&program).program.as_ref(), &program));
    let nested = |ty| Type::List(Box::new(Type::Box(Box::new(ty))));
    let TypeDefKind::Enum { variants } = &mut program.types[0].kind else {
        unreachable!()
    };
    variants[0].payload[0] = nested(Type::Function(Signature {
        parameters: vec![],
        result: Box::new(Type::Primitive(Primitive::Unit)),
        borrowed_result_source: None,
    }));
    let original = program.clone();
    let erased = erase(&program);
    let TypeDefKind::Enum { variants } = &erased.program.types[0].kind else {
        unreachable!()
    };
    assert_eq!(
        variants[0].payload,
        [nested(Type::Primitive(Primitive::U64))]
    );
    assert_eq!(program, original);
}
