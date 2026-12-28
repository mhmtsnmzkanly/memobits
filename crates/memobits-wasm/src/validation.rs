//! Pre-encoding validation of IR programs for the Wasm backend.
use super::*;

// The wrapper of an owned function type is lent and forwarded like any
// function value, so it is exempt from the heap record restrictions.
fn function_wrapper(types: &[TypeDef], id: &memobits_ir::TypeId) -> bool {
    types.get(id.0 as usize).is_some_and(|definition| {
        definition.path.module.as_slice() == ["\0tuple"] && definition.path.name.starts_with("fn(")
    })
}

fn heap_record(types: &[TypeDef], structs: &[StructLayout], ty: &Type) -> bool {
    matches!(ty, Type::Struct(id) if structs[id.0 as usize].has_string_fields() && !function_wrapper(types, id))
}

fn heap_record_ref(types: &[TypeDef], structs: &[StructLayout], ty: &Type) -> bool {
    matches!(ty, Type::Reference { inner, .. } if heap_record(types, structs, inner))
}

fn owner_transport(structs: &[StructLayout], ty: &Type) -> bool {
    matches!(ty, Type::Struct(id) if structs[id.0 as usize].is_owner_transport)
}

/// Erasure never changes the outer record or reference of a signature slot.
/// Its nominal layout is already erased on both the editor and emission paths.
pub(super) fn record_signature_error(
    types: &[TypeDef],
    structs: &[StructLayout],
    function: &Function,
) -> Option<Diagnostic> {
    let unsupported = |ty: &Type, owned: bool| {
        (owned && heap_record(types, structs, ty) && !owner_transport(structs, ty))
            || heap_record_ref(types, structs, ty)
    };
    let span = if let Some(index) = function
        .signature
        .parameters
        .iter()
        .position(|p| unsupported(&p.ty, p.access == memobits_ir::Access::Owned))
    {
        function
            .parameter_locals
            .get(index)
            .and_then(|local| function.locals.get(local.0 as usize))
            .map_or(function.span, |local| local.span)
    } else if unsupported(&function.signature.result, true) {
        function.span
    } else {
        return None;
    };
    Some(diagnostic(
        "this heap-owning struct shape can cross internal calls only as borrow or share parameters",
        Some(span),
    ))
}

/// Compute the heap addresses rooted in a named owner or lent parameter.
/// The IR validator checks access and the loan checker checks lifetime and
/// conflicts. Here every address must also have a stable Wasm storage root.
/// Follow a reference local only through its unique initialization. A cycle,
/// a rebind or a branch producing an arbitrary address cannot establish one.
fn named_heap_places(program: &Program, function: &Function) -> HashSet<Source> {
    use memobits_ir::Access;

    let mut pending = Vec::new();
    for (index, local) in function.locals.iter().enumerate() {
        if type_has_string_storage(&program.types, &local.ty) {
            pending.push(Source::Local(LocalId(index as u32)));
        }
    }
    for (&id, parameter) in function
        .parameter_locals
        .iter()
        .zip(&function.signature.parameters)
    {
        if matches!(parameter.access, Access::Borrow | Access::Share)
            && type_has_string_storage(&program.types, &parameter.ty)
        {
            pending.push(Source::Local(id));
        }
    }
    let mut edges = HashMap::<Source, Vec<Source>>::new();
    let mut origins = HashMap::<LocalId, Option<Source>>::new();
    for instruction in function.blocks.iter().flat_map(|block| &block.instructions) {
        match &instruction.kind {
            InstructionKind::Borrow { owner: base, .. }
            | InstructionKind::FieldAddr { base, .. }
            | InstructionKind::ElementAddr { base, .. }
            | InstructionKind::VariantAddr { base, .. } => {
                if let Some(value) = instruction.output {
                    edges
                        .entry(base.source)
                        .or_default()
                        .push(Source::Value(value));
                }
            }
            InstructionKind::Assign {
                target,
                value,
                initialize,
            } if matches!(
                function.locals[target.0 as usize].ty,
                Type::Reference { .. }
            ) =>
            {
                origins
                    .entry(*target)
                    .and_modify(|origin| *origin = None)
                    .or_insert(initialize.then_some(value.source));
            }
            _ => {}
        }
    }
    for (local, origin) in origins {
        if let Some(base) = origin {
            edges.entry(base).or_default().push(Source::Local(local));
        }
    }
    let mut rooted = HashSet::new();
    while let Some(source) = pending.pop() {
        if rooted.insert(source) {
            if let Some(children) = edges.remove(&source) {
                pending.extend(children);
            }
        }
    }
    rooted
}

pub(super) fn validate_string_struct_borrows(
    program: &Program,
    function: &Function,
    structs: &[StructLayout],
    uses: &[u32],
    errors: &mut Vec<Diagnostic>,
) {
    use memobits_ir::Access;

    let is_function_wrapper = |id: &memobits_ir::TypeId| function_wrapper(&program.types, id);
    let is_string_struct_ref = |ty: &Type| heap_record_ref(&program.types, structs, ty);

    if let Some(error) = record_signature_error(&program.types, structs, function) {
        errors.push(error);
    }

    for instruction in function.blocks.iter().flat_map(|block| &block.instructions) {
        let InstructionKind::Call {
            callee:
                Operand {
                    source: Source::Function(target),
                    ..
                },
            arguments,
        } = &instruction.kind
        else {
            continue;
        };
        let Some(callee) = program.functions.get(target.0 as usize) else {
            continue;
        };
        for (parameter, argument) in callee.signature.parameters.iter().zip(arguments) {
            if parameter.access == Access::Owned
                && owner_transport(structs, &parameter.ty)
                && !matches!(argument.source, Source::Local(local)
                    if function.locals.get(local.0 as usize).is_some_and(|value| value.ty == parameter.ty)
                        && argument.mode == memobits_ir::UseMode::Consume)
            {
                errors.push(diagnostic(
                    "an owned String struct or tuple argument must move directly from a named local of the same type",
                    argument.span,
                ));
            }
        }
    }

    if !function.values.iter().any(is_string_struct_ref)
        && !function
            .locals
            .iter()
            .any(|local| is_string_struct_ref(&local.ty))
    {
        return;
    }
    let instructions = || function.blocks.iter().flat_map(|block| &block.instructions);
    let producers: HashMap<_, _> = instructions()
        .filter_map(|instruction| instruction.output.map(|output| (output, instruction)))
        .collect();
    let rooted = named_heap_places(program, function);
    for (index, local) in function.locals.iter().enumerate() {
        if is_string_struct_ref(&local.ty)
            && !rooted.contains(&Source::Local(LocalId(index as u32)))
        {
            errors.push(diagnostic(
                "a heap-owning record loan must have a single initializer rooted in a named owner or lent parameter",
                Some(local.span),
            ));
            return;
        }
    }
    let mut projection_fields = HashMap::<memobits_ir::ValueId, u32>::new();
    let mut projection_reborrows =
        HashMap::<memobits_ir::ValueId, Vec<memobits_ir::ValueId>>::new();
    for instruction in instructions() {
        match &instruction.kind {
            InstructionKind::FieldAddr {
                base,
                access: Access::Borrow | Access::Share,
                ..
            } => {
                if let Source::Value(value) = base.source {
                    *projection_fields.entry(value).or_default() += 1;
                }
            }
            InstructionKind::ElementAddr {
                base,
                access: Access::Borrow | Access::Share,
                ..
            } => {
                if let Source::Value(value) = base.source {
                    *projection_fields.entry(value).or_default() += 1;
                }
            }
            InstructionKind::Borrow {
                owner:
                    Operand {
                        source: Source::Value(value),
                        ..
                    },
                access: Access::Borrow | Access::Share,
                ..
            } => {
                if let Some(output) = instruction.output {
                    projection_reborrows.entry(*value).or_default().push(output);
                }
            }
            InstructionKind::Assign {
                target,
                value:
                    Operand {
                        source: Source::Value(value),
                        ..
                    },
                ..
            } if rooted.contains(&Source::Local(*target))
                && is_string_struct_ref(&function.locals[target.0 as usize].ty) =>
            {
                *projection_fields.entry(*value).or_default() += 1;
            }
            InstructionKind::SwapPlaces { left, right } => {
                for operand in [left, right] {
                    if let Source::Value(value) = operand.source {
                        *projection_fields.entry(value).or_default() += 1;
                    }
                }
            }
            _ => {}
        }
    }
    fn is_projection_chain(
        value: memobits_ir::ValueId,
        uses: &[u32],
        projection_fields: &HashMap<memobits_ir::ValueId, u32>,
        projection_reborrows: &HashMap<memobits_ir::ValueId, Vec<memobits_ir::ValueId>>,
        visited: &mut HashSet<memobits_ir::ValueId>,
    ) -> bool {
        if !visited.insert(value) {
            return false;
        }
        let fields = projection_fields.get(&value).copied().unwrap_or_default();
        let reborrows = projection_reborrows
            .get(&value)
            .map_or(&[][..], Vec::as_slice);
        let recognized_uses = fields.saturating_add(reborrows.len() as u32);
        let valid = recognized_uses != 0
            && uses.get(value.0 as usize) == Some(&recognized_uses)
            && reborrows.iter().all(|child| {
                is_projection_chain(
                    *child,
                    uses,
                    projection_fields,
                    projection_reborrows,
                    visited,
                )
            });
        visited.remove(&value);
        valid
    }
    let projected_struct_refs: HashSet<_> = function
        .values
        .iter()
        .enumerate()
        .filter_map(|(index, ty)| {
            let value = memobits_ir::ValueId(index as u32);
            (is_string_struct_ref(ty)
                && is_projection_chain(
                    value,
                    uses,
                    &projection_fields,
                    &projection_reborrows,
                    &mut HashSet::new(),
                )
                && rooted.contains(&Source::Value(value)))
            .then_some(value)
        })
        .collect();
    // A call argument that is a reference produced by a single-use chain of
    // `borrow`/`share` reborrows and field or element projections is allowed
    // when the chain is rooted at a named owner (or a borrowed parameter) that
    // holds String storage: `grid[i][j].borrow()`, `bag.items[0].borrow()`,
    // `d.title.size()`.
    let single_use_chain = |value: ValueId, initial_uses: u32| -> Option<(Vec<ValueId>, Source)> {
        let mut current = value;
        let mut chain = Vec::new();
        loop {
            let expected_uses = if chain.is_empty() { initial_uses } else { 1 };
            if uses.get(current.0 as usize) != Some(&expected_uses)
                || chain.len() > function.values.len()
            {
                return None;
            }
            let producer = producers.get(&current)?;
            let base = match &producer.kind {
                InstructionKind::Borrow {
                    owner: base,
                    access: Access::Borrow | Access::Share,
                    ..
                }
                | InstructionKind::ElementAddr {
                    base,
                    access: Access::Borrow | Access::Share,
                    ..
                }
                | InstructionKind::FieldAddr {
                    base,
                    access: Access::Borrow | Access::Share,
                    ..
                } => base,
                _ => return None,
            };
            chain.push(current);
            match base.source {
                Source::Value(next) => current = next,
                root => return Some((chain, root)),
            }
        }
    };
    let mut allowed = HashSet::new();
    // A receiver borrow or the last projection of a boxed receiver may be unused
    // when argument evaluation exits. Every preceding address has exactly one
    // use in that chain, and its root must still be a named place.
    for (index, ty) in function.values.iter().enumerate() {
        let value = ValueId(index as u32);
        if !is_string_struct_ref(ty) || uses.get(index) != Some(&0) {
            continue;
        }
        if let Some((chain, root)) = single_use_chain(value, 0) {
            if rooted.contains(&root) {
                allowed.extend(chain);
            }
        }
    }
    // Borrowed function arguments are wrappers. The indirect call loads
    // the callable word through a field projection of the parameter.
    let scoped_callback = |callee: Source| {
        let Source::Value(id) = callee else {
            return false;
        };
        let Some(InstructionKind::Load { reference }) = producers.get(&id).map(|i| &i.kind) else {
            return false;
        };
        let Source::Value(field) = reference.source else {
            return false;
        };
        let Some((chain, Source::Local(local))) = single_use_chain(field, 1) else {
            return false;
        };
        // An indexed callback also loads the callable word from a wrapper.
        // Require a single-use projection rooted in a named local.
        if uses.get(id.0 as usize) == Some(&1)
            && matches!(producers.get(&field).map(|i| &i.kind),
                Some(InstructionKind::FieldAddr { field: 0, access: Access::Borrow, .. }))
            && chain.get(1).is_some_and(|element| {
            matches!(producers.get(element).map(|i| &i.kind),
                Some(InstructionKind::ElementAddr { access: Access::Borrow, .. }))
            && matches!(&function.values[element.0 as usize],
                Type::Reference { inner, .. } if matches!(inner.as_ref(), Type::Struct(id) if is_function_wrapper(id)))
        }) {
            return true;
        }
        function
            .parameter_locals
            .iter()
            .zip(&function.signature.parameters)
            .any(|(id, parameter)| {
                *id == local
                    && matches!(parameter.access, Access::Borrow | Access::Share)
                    && matches!(&parameter.ty, Type::Struct(id) if is_function_wrapper(id))
            })
    };
    for instruction in instructions() {
        // A scoped callback receives the same frame addresses as a direct
        // callee. Keep the named-root and single-use checks for each loan.
        let arguments = match &instruction.kind {
            InstructionKind::Call { callee, arguments }
                if matches!(callee.source, Source::Function(_))
                    || scoped_callback(callee.source) =>
            {
                arguments
            }
            InstructionKind::ClosureNew { captures, .. } => captures,
            _ => continue,
        };
        for argument in arguments {
            // Named loans pass their checked frame address unchanged.
            let Source::Value(value) = argument.source else {
                continue;
            };
            if let Some((chain, root)) = single_use_chain(value, 1) {
                if rooted.contains(&root) {
                    allowed.extend(chain);
                }
            }
        }
    }
    if function.values.iter().enumerate().any(|(index, ty)| {
        is_string_struct_ref(ty)
            && !allowed.contains(&ValueId(index as u32))
            && !projected_struct_refs.contains(&ValueId(index as u32))
    }) {
        errors.push(diagnostic(
            "a heap-owning record loan requires a named root and a supported projection, local binding or internal call",
            Some(function.span),
        ));
    }
}

pub(super) fn unsupported_instruction(instruction: &Instruction) -> Option<String> {
    match &instruction.kind {
        InstructionKind::Constant(_)
        | InstructionKind::EndStructLocal { .. }
        | InstructionKind::EndStringLocal { .. }
        | InstructionKind::DropLocal { .. }
        | InstructionKind::Assert { .. }
        | InstructionKind::Capture(_)
        | InstructionKind::Copy { .. }
        | InstructionKind::StringLen { .. }
        | InstructionKind::StringSearch { .. }
        | InstructionKind::ListGet { .. }
        | InstructionKind::ListRead { .. }
        | InstructionKind::CollectionSearch { .. }
        | InstructionKind::ListLen { .. }
        | InstructionKind::ListCapacity { .. }
        | InstructionKind::ListPush { .. }
        | InstructionKind::ListPop { .. }
        | InstructionKind::ListClear { .. }
        | InstructionKind::ListReserve { .. }
        | InstructionKind::ListTryReserve { .. }
        | InstructionKind::ListShrink { .. }
        | InstructionKind::ListRemove { .. }
        | InstructionKind::ListInsert { .. }
        | InstructionKind::EndListLocal { .. }
        | InstructionKind::EmptyList
        | InstructionKind::InitConcatString { .. }
        | InstructionKind::AppendString { .. }
        | InstructionKind::StringEquals { .. }
        | InstructionKind::InitInterpolatedString { .. }
        | InstructionKind::StringIsCharBoundary { .. }
        | InstructionKind::StringByteAt { .. }
        | InstructionKind::StringScalarAt { .. }
        | InstructionKind::StringNextScalar { .. }
        | InstructionKind::StringSlice { .. }
        | InstructionKind::StringView { .. }
        | InstructionKind::StringScalarRead { .. }
        | InstructionKind::ValidateUtf8 { .. }
        | InstructionKind::Assign { .. } => None,
        InstructionKind::Cast { .. } | InstructionKind::CharFromU32 { .. } => None,
        InstructionKind::Borrow { .. }
        | InstructionKind::Load { .. }
        | InstructionKind::Store { .. }
        | InstructionKind::SwapPlaces { .. }
        | InstructionKind::ReplaceStringField { .. } => None,
        InstructionKind::ArrayNew { .. } | InstructionKind::ElementAddr { .. } => None,
        InstructionKind::StructNew { .. }
        | InstructionKind::EnumNew { .. }
        | InstructionKind::FieldAddr { .. }
        | InstructionKind::VariantAddr { .. }
        | InstructionKind::Extract { .. }
        | InstructionKind::EnumTag { .. }
        | InstructionKind::VariantExtract { .. } => None,
        // Calls through function values are erased to `call_indirect`.
        InstructionKind::Call { .. } => None,
        InstructionKind::ClosureNew { .. } => None,
        InstructionKind::ClosureOwned { .. } => None,
        InstructionKind::Unary { .. } => None,
        InstructionKind::Binary {
            op: BinaryOp::And | BinaryOp::Or,
            ..
        } => Some(
            "logical and/or must be lowered to control flow before Wasm code generation".into(),
        ),
        InstructionKind::Binary { .. } => None,
    }
}

pub(super) fn primitive_signature<'a>(
    mut parameters: impl Iterator<Item = &'a memobits_ir::ParameterType>,
    result: &Type,
) -> bool {
    parameters.all(|p| match p.access {
        memobits_ir::Access::Owned => {
            matches!(
                p.ty,
                Type::Primitive(_)
                    | Type::EmbeddedBytes
                    | Type::String
                    | Type::List(_)
                    | Type::Box(_)
                    | Type::Array { .. }
                    | Type::Struct(_)
                    | Type::Enum(_)
            )
        }
        memobits_ir::Access::Borrow | memobits_ir::Access::Share => {
            matches!(p.ty, Type::List(_) | Type::Box(_))
                || matches!(p.ty, Type::Primitive(kind) if kind != Primitive::Unit)
                || matches!(
                    p.ty,
                    Type::String | Type::Array { .. } | Type::Struct(_) | Type::Enum(_)
                )
        }
    }) && matches!(
        result,
        Type::Primitive(_)
            | Type::EmbeddedBytes
            | Type::String
            | Type::List(_)
            | Type::Box(_)
            | Type::Array { .. }
            | Type::Struct(_)
            | Type::Enum(_)
    )
}

pub(super) fn supported_type(ty: &Type) -> bool {
    match ty {
        Type::Primitive(_) | Type::EmbeddedBytes => true,
        // A struct or enum is an inline frame-cell value, passed internally by address.
        Type::String | Type::Struct(_) | Type::Enum(_) => true,
        Type::List(element) | Type::Box(element) => supported_type(element),
        Type::Reference {
            access: memobits_ir::Access::Borrow | memobits_ir::Access::Share,
            inner,
        } if matches!(inner.as_ref(), Type::List(_) | Type::Box(_)) => supported_type(inner),
        Type::Reference {
            access: memobits_ir::Access::Borrow,
            inner,
        } if matches!(
            inner.as_ref(),
            Type::Reference {
                access: memobits_ir::Access::Borrow,
                inner,
            } if **inner == Type::String
        ) =>
        {
            true
        }
        Type::Reference {
            access: memobits_ir::Access::Borrow | memobits_ir::Access::Share,
            inner,
        } => match inner.as_ref() {
            Type::Primitive(kind) => *kind != Primitive::Unit,
            array @ Type::Array { .. } => supported_type(array),
            Type::String | Type::Struct(_) | Type::Enum(_) => true,
            _ => false,
        },
        Type::Array { element, .. } => match element.as_ref() {
            Type::Primitive(kind) => *kind != Primitive::Unit,
            nested @ (Type::Array { .. } | Type::List(_) | Type::Box(_)) => supported_type(nested),
            Type::String | Type::Struct(_) | Type::Enum(_) => true,
            _ => false,
        },
        _ => false,
    }
}
