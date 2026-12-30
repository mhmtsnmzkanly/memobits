//! Activation frame layout planning for locals, aggregates, closures, and views.
use super::*;

/// Identity of an array cell owner within one function.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Slot {
    Local(u32),
    Value(u32),
}

/// Inline storage for an array-typed local or value. Nested arrays are laid
/// out contiguously row by row, so a cell is just an offset and a byte size.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct ArrayCell {
    pub(super) offset: u32,
    pub(super) size: u32,
}

/// Address-taken primitive owners have one authoritative cell per activation.
/// Reference locals and values carry the cell address rather than own a cell.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct FrameLayout<'a> {
    pub(super) slots: BTreeMap<u32, FrameSlot>,
    /// Every array- or struct-typed local and value owns one inline cell.
    pub(super) arrays: BTreeMap<Slot, ArrayCell>,
    /// Layout of each struct type, indexed by `TypeId`.
    pub(super) structs: &'a [StructLayout],
    /// Environment record of each closure value (by output value): one 32-bit
    /// capture address per capture.
    pub(super) closures: BTreeMap<u32, u32>,
    /// Clipped String descriptors owned by individual StringView sites.
    pub(super) views: BTreeMap<u32, u32>,
    /// Borrowed result descriptors owned by individual call results.
    pub(super) returned_views: BTreeMap<u32, u32>,
    pub(super) size: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct FrameSlot {
    pub(super) local: LocalId,
    pub(super) offset: u32,
    pub(super) size: u32,
    pub(super) align: u32,
    pub(super) ty: Primitive,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct FrameLayoutError {
    pub(super) message: String,
    pub(super) span: Option<Span>,
}

impl<'a> FrameLayout<'a> {
    /// Layout for a function that uses no struct types.
    #[cfg(test)]
    pub(super) fn for_function(function: &Function) -> Result<Self, FrameLayoutError> {
        Self::for_function_in(&[], &[], function, DEFAULT_STACK_SIZE)
    }

    /// Lay out one activation frame. A frame larger than `stack_size` can never
    /// run, so it is a compile-time diagnostic; source-supplied array lengths
    /// therefore cannot request memory beyond the configured stack.
    pub(super) fn for_function_in(
        types: &[TypeDef],
        structs: &'a [StructLayout],
        function: &Function,
        stack_size: u32,
    ) -> Result<Self, FrameLayoutError> {
        // Most scalar functions never present an alias candidate.
        let mut counts = None;
        let aliases = construction_aliases(function, |index| {
            counts.get_or_insert_with(|| value_use_counts(function))[index]
        });
        Self::with_aliases(types, structs, function, stack_size, &aliases)
    }

    pub(super) fn with_aliases(
        types: &[TypeDef],
        structs: &'a [StructLayout],
        function: &Function,
        stack_size: u32,
        aliases: &BTreeMap<u32, u32>,
    ) -> Result<Self, FrameLayoutError> {
        let mut owners = BTreeSet::new();
        for block in &function.blocks {
            for instruction in &block.instructions {
                let InstructionKind::Borrow { owner, .. } = &instruction.kind else {
                    continue;
                };
                let error = |message: String| FrameLayoutError {
                    message,
                    span: owner.span.or(instruction.span),
                };
                let ty = match owner.source {
                    Source::Local(local) => {
                        &function
                            .locals
                            .get(local.0 as usize)
                            .ok_or_else(|| {
                                error(format!("borrow owner local {:?} is out of range", local))
                            })?
                            .ty
                    }
                    Source::Value(value) => {
                        function.values.get(value.0 as usize).ok_or_else(|| {
                            error(format!("borrow owner value {:?} is out of range", value))
                        })?
                    }
                    Source::Function(_) => {
                        return Err(error(
                            "borrowing a function is not supported by frame layout".into(),
                        ));
                    }
                };
                match ty {
                    Type::Primitive(primitive) => {
                        let Source::Local(local) = owner.source else {
                            return Err(error("borrowing a primitive temporary is not supported by frame layout".into()));
                        };
                        storage_layout(*primitive).map_err(error)?;
                        owners.insert(local.0);
                    }
                    Type::Reference { access: memobits_ir::Access::Borrow | memobits_ir::Access::Share, inner } => {
                        match inner.as_ref() {
                            Type::Primitive(primitive) => {
                                storage_layout(*primitive).map_err(error)?;
                            }
                            Type::String | Type::List(_) | Type::Box(_) | Type::Array { .. } | Type::Struct(_) | Type::Enum(_) => {}
                            _ => return Err(error("nested or non-primitive references are not supported by frame layout".into())),
                        }
                        // A reference already carries its owner's address. Reborrowing
                        // it must never create a second authoritative owner cell.
                    }
                    // An array owner already has its cell (one per array local or value).
                    Type::String | Type::List(_) | Type::Box(_) | Type::Array { .. } | Type::Struct(_) | Type::Enum(_) => {}
                    _ => return Err(error("Owned references and non-primitive owners are not supported by frame layout".into())),
                }
            }
        }

        let mut slots = BTreeMap::new();
        let mut offset = 0u32;
        for local_index in owners {
            let local_id = LocalId(local_index);
            let local = &function.locals[local_index as usize];
            let Type::Primitive(ty) = local.ty else {
                unreachable!("owner type was checked above")
            };
            let (size, align) = storage_layout(ty).expect("type checked above");
            offset = align_up(offset, align).ok_or_else(|| FrameLayoutError {
                message: "owner frame layout exceeds the 32-bit address space".into(),
                span: Some(local.span),
            })?;
            let end = offset.checked_add(size).ok_or_else(|| FrameLayoutError {
                message: "owner frame layout exceeds the 32-bit address space".into(),
                span: Some(local.span),
            })?;
            slots.insert(
                local_index,
                FrameSlot {
                    local: local_id,
                    offset,
                    size,
                    align,
                    ty,
                },
            );
            offset = end;
        }
        let array_types = function
            .locals
            .iter()
            .enumerate()
            .map(|(index, local)| (Slot::Local(index as u32), &local.ty, Some(local.span)))
            .chain(
                function
                    .values
                    .iter()
                    .enumerate()
                    .map(|(index, ty)| (Slot::Value(index as u32), ty, None)),
            );
        let mut arrays = BTreeMap::new();
        for (slot, ty, span) in array_types {
            if !is_aggregate(ty) {
                continue;
            }
            if matches!(slot, Slot::Value(value) if aliases.contains_key(&value)) {
                continue;
            }
            let error = |message: &str| FrameLayoutError {
                message: message.into(),
                span: span.or(Some(function.span)),
            };
            let what = if *ty == Type::String {
                "String"
            } else if matches!(ty, Type::List(_)) {
                "List"
            } else if matches!(ty, Type::Box(_)) {
                "Box"
            } else if matches!(ty, Type::Struct(_)) {
                "struct"
            } else if matches!(ty, Type::Enum(_)) {
                "enum"
            } else {
                "array"
            };
            let too_large = |size: Option<u64>| {
                error(&stack_exceeded(
                    what,
                    size.map_or("more than 4 GiB".into(), |s| format!("{s} bytes")),
                    stack_size,
                ))
            };
            let (bytes, align) = aggregate_layout(structs, ty).map_err(|m| {
                if m == LAYOUT_OVERFLOW {
                    too_large(None)
                } else {
                    error(&m)
                }
            })?;
            offset = align_up(offset, align).ok_or_else(|| too_large(None))?;
            let end = offset.checked_add(bytes).ok_or_else(|| too_large(None))?;
            if end > stack_size {
                return Err(too_large(Some(u64::from(end))));
            }
            arrays.insert(
                slot,
                ArrayCell {
                    offset,
                    size: bytes,
                },
            );
            offset = end;
        }
        for (&value, &local) in aliases {
            if let Some(cell) = arrays.get(&Slot::Local(local)).copied() {
                arrays.insert(Slot::Value(value), cell);
            }
        }
        let mut closures = BTreeMap::new();
        for instruction in function.blocks.iter().flat_map(|block| &block.instructions) {
            let (InstructionKind::ClosureNew { captures, .. }, Some(output)) =
                (&instruction.kind, instruction.output)
            else {
                continue;
            };
            offset = align_up(offset, 4).ok_or_else(|| FrameLayoutError {
                message: stack_exceeded(
                    "closure environment",
                    "more than 4 GiB".into(),
                    stack_size,
                ),
                span: Some(function.span),
            })?;
            closures.insert(output.0, offset);
            offset = offset
                .checked_add(4 * captures.len() as u32)
                .ok_or_else(|| FrameLayoutError {
                    message: stack_exceeded(
                        "closure environment",
                        "more than 4 GiB".into(),
                        stack_size,
                    ),
                    span: Some(function.span),
                })?;
        }
        let mut views = BTreeMap::new();
        for instruction in function.blocks.iter().flat_map(|block| &block.instructions) {
            let (InstructionKind::StringView { .. }, Some(output)) =
                (&instruction.kind, instruction.output)
            else {
                continue;
            };
            offset =
                align_up(offset, string_descriptor::ALIGN).ok_or_else(|| FrameLayoutError {
                    message: stack_exceeded(
                        "String view descriptor",
                        "more than 4 GiB".into(),
                        stack_size,
                    ),
                    span: instruction.span,
                })?;
            views.insert(output.0, offset);
            offset =
                offset
                    .checked_add(string_descriptor::SIZE)
                    .ok_or_else(|| FrameLayoutError {
                        message: stack_exceeded(
                            "String view descriptor",
                            "more than 4 GiB".into(),
                            stack_size,
                        ),
                        span: instruction.span,
                    })?;
        }
        let mut returned_views = BTreeMap::new();
        for instruction in function.blocks.iter().flat_map(|block| &block.instructions) {
            let (InstructionKind::Call { .. }, Some(output)) =
                (&instruction.kind, instruction.output)
            else {
                continue;
            };
            if !matches!(
                function.values.get(output.0 as usize),
                Some(Type::Enum(_) | Type::Struct(_) | Type::Array { .. })
            ) {
                continue;
            }
            offset =
                align_up(offset, string_descriptor::ALIGN).ok_or_else(|| FrameLayoutError {
                    message: stack_exceeded(
                        "returned String view descriptor",
                        "more than 4 GiB".into(),
                        stack_size,
                    ),
                    span: instruction.span,
                })?;
            returned_views.insert(output.0, offset);
            let descriptor_count = function.values.get(output.0 as usize).map_or(1, |ty| {
                u32::try_from(memobits_ir::borrowed_string_option_count_in(types, ty))
                    .unwrap_or(u32::MAX)
                    .max(1)
            });
            offset = offset
                .checked_add(
                    string_descriptor::SIZE
                        .checked_mul(descriptor_count)
                        .ok_or_else(|| FrameLayoutError {
                            message: stack_exceeded(
                                "returned String view descriptors",
                                "more than 4 GiB".into(),
                                stack_size,
                            ),
                            span: instruction.span,
                        })?,
                )
                .ok_or_else(|| FrameLayoutError {
                    message: stack_exceeded(
                        "returned String view descriptor",
                        "more than 4 GiB".into(),
                        stack_size,
                    ),
                    span: instruction.span,
                })?;
        }
        let size = if slots.is_empty()
            && arrays.is_empty()
            && closures.is_empty()
            && views.is_empty()
            && returned_views.is_empty()
        {
            0
        } else {
            align_up(offset, 16)
                .ok_or_else(|| FrameLayoutError {
                    message: stack_exceeded("owner", "more than 4 GiB".into(), stack_size),
                    span: Some(function.span),
                })?
                .max(16)
        };
        if size > stack_size {
            return Err(FrameLayoutError {
                message: stack_exceeded("activation", format!("{size} bytes"), stack_size),
                span: Some(function.span),
            });
        }
        Ok(Self {
            slots,
            arrays,
            structs,
            closures,
            views,
            returned_views,
            size,
        })
    }
}

pub(super) fn stack_exceeded(what: &str, size: String, stack_size: u32) -> String {
    format!(
        "{what} frame layout of {size} exceeds the configured stack size of {stack_size} bytes; raise [host.<name>].stack_size"
    )
}

pub(super) fn value_use_counts(function: &Function) -> Vec<u32> {
    let mut uses = vec![0u32; function.values.len()];
    let mut count = |operand: &Operand| {
        if let Source::Value(value) = operand.source {
            if let Some(slot) = uses.get_mut(value.0 as usize) {
                *slot += 1;
            }
        }
    };
    let count_edge = |edge: &memobits_ir::Edge, count: &mut dyn FnMut(&Operand)| {
        edge.arguments.iter().for_each(&mut *count);
    };
    for block in &function.blocks {
        for instruction in &block.instructions {
            match &instruction.kind {
                InstructionKind::ListPush { value, .. } => count(value),
                InstructionKind::ListReserve { additional, .. } => count(additional),
                InstructionKind::ListTryReserve { additional, .. } => count(additional),
                InstructionKind::ListRemove { index, .. } => count(index),
                InstructionKind::ListInsert { index, value, .. } => {
                    count(index);
                    count(value);
                }
                InstructionKind::AppendString { owner, suffix } => {
                    count(owner);
                    count(suffix);
                }
                InstructionKind::ListClear { .. }
                | InstructionKind::ListShrink { .. }
                | InstructionKind::ListPop { .. } => {}
                InstructionKind::EndListLocal { .. }
                | InstructionKind::DropLocal { .. }
                | InstructionKind::EmptyList
                | InstructionKind::Constant(_)
                | InstructionKind::EndStructLocal { .. }
                | InstructionKind::EndStringLocal { .. } => {}
                InstructionKind::Capture(operand)
                | InstructionKind::Assert { condition: operand }
                | InstructionKind::Copy { source: operand }
                | InstructionKind::ListLen { source: operand }
                | InstructionKind::ListCapacity { source: operand }
                | InstructionKind::StringLen { source: operand }
                | InstructionKind::Borrow { owner: operand, .. }
                | InstructionKind::Load { reference: operand }
                | InstructionKind::Unary { operand, .. }
                | InstructionKind::Cast { value: operand, .. }
                | InstructionKind::CharFromU32 { value: operand }
                | InstructionKind::Assign { value: operand, .. }
                | InstructionKind::ReplaceStringField { value: operand, .. } => count(operand),
                InstructionKind::ListGet {
                    source,
                    index: offset,
                }
                | InstructionKind::ListRead {
                    source,
                    index: offset,
                }
                | InstructionKind::CollectionSearch {
                    source,
                    value: offset,
                    ..
                }
                | InstructionKind::ValidateUtf8 {
                    source,
                    length: offset,
                    ..
                }
                | InstructionKind::StringIsCharBoundary { source, offset }
                | InstructionKind::StringByteAt { source, offset }
                | InstructionKind::StringScalarAt { source, offset }
                | InstructionKind::StringNextScalar { source, offset }
                | InstructionKind::StringScalarRead { source, offset, .. } => {
                    count(source);
                    count(offset);
                }
                InstructionKind::StringSearch {
                    source,
                    needle,
                    start,
                    ..
                } => {
                    count(source);
                    count(needle);
                    if let Some(start) = start {
                        count(start);
                    }
                }
                InstructionKind::StringSlice { source, start, end } => {
                    count(source);
                    count(start);
                    count(end);
                }
                InstructionKind::StringView {
                    source,
                    start,
                    end,
                    error,
                    ..
                } => {
                    count(source);
                    count(start);
                    count(end);
                    if let Some(error) = error {
                        count(error);
                    }
                }
                InstructionKind::ArrayNew { init } => {
                    if let ArrayInit::Elements(elements) = init {
                        elements.iter().for_each(&mut count);
                    }
                }
                InstructionKind::ElementAddr { base, index, .. } => {
                    count(base);
                    count(index);
                }
                InstructionKind::FieldAddr { base, .. }
                | InstructionKind::VariantAddr { base, .. }
                | InstructionKind::Extract { base, .. }
                | InstructionKind::EnumTag { base }
                | InstructionKind::VariantExtract { base, .. } => count(base),
                InstructionKind::StructNew { fields, .. } => fields.iter().for_each(&mut count),
                InstructionKind::EnumNew { payload, .. } => payload.iter().for_each(&mut count),
                InstructionKind::InitConcatString { strings, .. }
                | InstructionKind::StringEquals { strings } => strings.iter().for_each(&mut count),
                InstructionKind::InitInterpolatedString { parts, .. } => {
                    for part in parts {
                        if let memobits_ir::InterpolationPart::Value(operand)
                        | memobits_ir::InterpolationPart::FormattedValue(operand, _) = part
                        {
                            count(operand);
                        }
                    }
                }
                InstructionKind::Store { reference, value } => {
                    count(reference);
                    count(value);
                }
                InstructionKind::SwapPlaces { left, right } => {
                    count(left);
                    count(right);
                }
                InstructionKind::Binary { left, right, .. } => {
                    count(left);
                    count(right);
                }
                InstructionKind::Call { callee, arguments } => {
                    count(callee);
                    arguments.iter().for_each(&mut count);
                }
                InstructionKind::ClosureNew { captures, .. } => {
                    captures.iter().for_each(&mut count)
                }
                InstructionKind::ClosureOwned { env, .. } => count(env),
            }
        }
        match &block.terminator.kind {
            TerminatorKind::Goto(edge) => count_edge(edge, &mut count),
            TerminatorKind::Branch {
                condition,
                then_edge,
                else_edge,
            } => {
                count(condition);
                count_edge(then_edge, &mut count);
                count_edge(else_edge, &mut count);
            }
            TerminatorKind::Switch {
                tag,
                targets,
                default,
                ..
            } => {
                count(tag);
                for edge in targets.iter().map(|(_, edge)| edge).chain(default) {
                    count_edge(edge, &mut count);
                }
            }
            TerminatorKind::Return(value) => value.iter().for_each(&mut count),
            TerminatorKind::Unreachable => {}
        }
    }
    uses
}

/// Array values built and immediately assigned to a local share that local's
/// cell, so the array is constructed in place instead of occupying a second
/// cell and being copied. The pattern is an `ArrayNew` or array `Capture`
/// whose output is consumed only by the very next instruction, an `Assign` to
/// a distinct array local. Element operands are scalars, so constructing into
/// the destination cannot read the cell being written.
pub(super) fn construction_aliases(
    function: &Function,
    mut uses: impl FnMut(usize) -> u32,
) -> BTreeMap<u32, u32> {
    let mut aliases = BTreeMap::new();
    for block in &function.blocks {
        for (position, producer) in block.instructions.iter().enumerate() {
            let mut after = block.instructions[position + 1..].iter();
            let has_staged_string = matches!(&producer.kind, InstructionKind::StructNew { fields, .. }
                if fields.iter().any(|operand| matches!(operand.source, Source::Local(id)
                    if matches!(function.locals[id.0 as usize].ty,
                        Type::String | Type::List(_) | Type::Box(_) | Type::Struct(_) | Type::Enum(_) | Type::Array { .. }))));
            let consumer = if has_staged_string {
                // Initializer slots end after the constructor has moved from them.
                after.find(|inst| {
                    !matches!(
                        inst.kind,
                        InstructionKind::EndStringLocal { .. }
                            | InstructionKind::EndListLocal { .. }
                            | InstructionKind::EndStructLocal { .. }
                    )
                })
            } else {
                after.next()
            };
            let Some(consumer) = consumer else { continue };
            let Some(output) = producer.output else {
                continue;
            };
            let InstructionKind::Assign {
                target,
                value:
                    Operand {
                        source: Source::Value(assigned),
                        mode,
                        ..
                    },
                initialize,
            } = &consumer.kind
            else {
                continue;
            };
            if has_staged_string && (!initialize || *mode != memobits_ir::UseMode::Consume) {
                continue;
            }
            if !initialize && matches!(producer.kind, InstructionKind::EmptyList) {
                // The previous List descriptor must survive until the replacement.
                continue;
            }
            let source_is_target = matches!(
                &producer.kind,
                InstructionKind::Capture(Operand { source: Source::Local(local), .. }) if local == target
            );
            let array = |ty: Option<&Type>| {
                matches!(
                    ty,
                    Some(
                        Type::String
                            | Type::List(_)
                            | Type::Box(_)
                            | Type::Array { .. }
                            | Type::Struct(_)
                            | Type::Enum(_)
                    )
                )
            };
            if *assigned == output
                && matches!(
                    producer.kind,
                    InstructionKind::EmptyList
                        | InstructionKind::ArrayNew { .. }
                        | InstructionKind::StructNew { .. }
                        | InstructionKind::EnumNew { .. }
                        | InstructionKind::Capture(_)
                )
                && array(function.values.get(output.0 as usize))
                && function.values.get(output.0 as usize)
                    == function.locals.get(target.0 as usize).map(|l| &l.ty)
                && !source_is_target
                && uses(output.0 as usize) == 1
            {
                aliases.insert(output.0, target.0);
            }
        }
    }
    aliases
}
