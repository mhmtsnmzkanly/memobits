//! Data-only typed control-flow IR. Construction and semantic proof belong to
//! analysis passes; `validate` performs structural and selected type checks.

mod ids;
mod inst;
mod ops;
mod owner_model;
mod program;
mod scoped_string;
mod type_queries;
mod types;
mod validate;

pub use ids::{
    BlockId, CanonicalFunction, CanonicalType, FunctionId, LoanId, LocalId, TypeId, ValueId,
    HOST_IMPORT_MODULE,
};
pub use inst::{Edge, Instruction, InstructionKind, Terminator, TerminatorKind};
pub use ops::{
    ArrayInit, BinaryOp, Constant, InterpolationAlignment, InterpolationFormat, InterpolationPart,
    InterpolationRadix, Operand, Source, StringSearchMode, UnaryOp, UseMode,
};
pub use owner_model::{
    is_nominal_string_owner, is_string_owner_transport, OwnerStructDef, OwnerTyView, OwnerTypeModel,
};
pub use program::{Block, Function, Local, LocalKind, Program, ValidationError};
pub use scoped_string::HeapStrings;
pub use types::{
    Access, EntryOutcome, ErrorAncestry, FieldDef, ParameterType, Primitive, Signature, Type,
    TypeDef, TypeDefKind, VariantDef,
};
use validate::cfg::outgoing_edges;
use validate::{is_console_read_line, is_host_import, output_type, push};

/// The base operand of a projection, seen as a plain loan when the access is a
/// share (the heap-String check treats borrows and shares of an owner alike).
fn projection_base(base: &Operand, access: Access) -> Operand {
    let mut base = *base;
    if access == Access::Share && base.mode == UseMode::Share {
        base.mode = UseMode::Borrow;
    }
    base
}

fn operand_type_of(function: &Function, source: Source) -> Option<&Type> {
    match source {
        Source::Local(local) => function.locals.get(local.0 as usize).map(|l| &l.ty),
        Source::Value(value) => function.values.get(value.0 as usize),
        Source::Function(_) => None,
    }
}

pub(crate) fn validate_operand_escapes(
    program: &Program,
    function: &Function,
    id: FunctionId,
    heap_strings: &[HeapStrings],
    errors: &mut Vec<ValidationError>,
) {
    let taken = program.address_taken();
    let mut read_only = vec![false; function.values.len()];
    for block in &function.blocks {
        for instruction in &block.instructions {
            if matches!(&instruction.kind, InstructionKind::Load { .. }) {
                if let Some(output) = instruction.output {
                    if let Some(slot) = read_only.get_mut(output.0 as usize) {
                        *slot = true;
                    }
                }
            }
        }
    }

    let mut changed = true;
    while changed {
        changed = false;
        for block in &function.blocks {
            for instruction in &block.instructions {
                if let InstructionKind::Capture(operand) = &instruction.kind {
                    if operand_is_read_only(operand, &read_only) {
                        if let Some(output) = instruction.output {
                            if let Some(slot) = read_only.get_mut(output.0 as usize) {
                                if !*slot {
                                    *slot = true;
                                    changed = true;
                                }
                            }
                        }
                    }
                }
            }
            for edge in outgoing_edges(&block.terminator.kind) {
                let Some(target) = function.blocks.get(edge.target.0 as usize) else {
                    continue;
                };
                for (argument, parameter) in edge.arguments.iter().zip(&target.parameters) {
                    if operand_is_read_only(argument, &read_only) {
                        if let Some(slot) = read_only.get_mut(parameter.0 as usize) {
                            if !*slot {
                                *slot = true;
                                changed = true;
                            }
                        }
                    }
                }
            }
        }
    }

    let shares = scoped_string::share_borrows(function);
    for (index, block) in function.blocks.iter().enumerate() {
        let block_id = Some(BlockId(index as u32));
        let list_return = scoped_string::return_capture(block).filter(|(_, source)| {
            matches!(
                function.signature.result.as_ref(),
                Type::List(_) | Type::Box(_)
            ) && function
                .locals
                .get(source.0 as usize)
                .is_some_and(|local| &local.ty == function.signature.result.as_ref())
        });
        if matches!(
            function.signature.result.as_ref(),
            Type::List(_) | Type::Box(_)
        ) && !is_host_import(function)
            && matches!(&block.terminator.kind, TerminatorKind::Return(_))
            && list_return.is_none()
        {
            push(
                errors,
                id,
                block_id,
                "List return requires a named whole local",
            );
        }
        for (position, instruction) in block.instructions.iter().enumerate() {
            if let InstructionKind::Capture(_) = &instruction.kind {
                if matches!(
                    output_type(function, instruction.output),
                    Some(Type::List(_) | Type::Box(_))
                ) && !list_return.is_some_and(|(returned, _)| returned == position)
                    && !instruction.output.is_some_and(|output| {
                        // A List moved into an outer List element, an enum
                        // payload, a struct field, an array element or an
                        // owned call argument.
                        let consumes = |operand: &Operand| {
                            operand.source == Source::Value(output)
                                && operand.mode == UseMode::Consume
                        };
                        block.instructions[position + 1..]
                            .iter()
                            .any(|candidate| match &candidate.kind {
                                InstructionKind::ListPush { value, .. }
                                | InstructionKind::ListInsert { value, .. } => consumes(value),
                                InstructionKind::EnumNew { payload, .. } => {
                                    payload.iter().any(consumes)
                                }
                                InstructionKind::StructNew { fields, .. } => {
                                    fields.iter().any(consumes)
                                }
                                InstructionKind::ArrayNew {
                                    init: ArrayInit::Elements(elements),
                                } => elements.iter().any(consumes),
                                _ => false,
                            })
                    })
                {
                    push(
                        errors,
                        id,
                        block_id,
                        "List moves currently require a new local binding or a direct return",
                    );
                }
            }

            if matches!(
                instruction.kind,
                InstructionKind::ValidateUtf8 {
                    construct_string: true,
                    ..
                }
            ) && !instruction
                .output
                .is_some_and(|value| heap_strings[id.0 as usize].approved_ok.contains(&value))
            {
                push(
                    errors,
                    id,
                    Some(BlockId(index as u32)),
                    "UTF-8 String result must be returned directly or immediately matched with explicit Ok(value) and Err arms",
                );
            }
            if let InstructionKind::ClosureNew {
                function: closure,
                captures,
            } = &instruction.kind
            {
                // The closure's String writes go through shares of whole
                // mutable locals of its creator, like a direct call's.
                let declared = program.functions[closure.0 as usize]
                    .signature
                    .parameters
                    .len()
                    - captures.len();
                for parameter in &heap_strings[closure.0 as usize].writes_heap {
                    if parameter
                        .checked_sub(declared)
                        .and_then(|offset| captures.get(offset))
                        .and_then(|capture| {
                            scoped_string::direct_share_owner(function, &shares, capture)
                        })
                        .is_none()
                    {
                        push(
                            errors,
                            id,
                            block_id,
                            "heap String replacement requires a direct share of a whole mutable caller local",
                        );
                    }
                }
            }
            if let InstructionKind::Call { callee, arguments } = &instruction.kind {
                // A call through a function value can reach every address-taken
                // function of its signature; their facts combine.
                let targets = scoped_string::call_targets(program, function, callee, &taken);
                let result = match callee.source {
                    Source::Function(target) => program
                        .functions
                        .get(target.0 as usize)
                        .map(|f| f.signature.result.as_ref()),
                    source => match operand_type_of(function, source) {
                        Some(Type::Function(signature)) => Some(signature.result.as_ref()),
                        _ => None,
                    },
                };
                if let (Some(result), false) = (result, targets.is_empty()) {
                    let facts = &HeapStrings {
                        returns_heap: targets.iter().any(|t| heap_strings[*t].returns_heap),
                        // A closure's capture parameters are written through
                        // its environment, not through the call's arguments.
                        writes_heap: targets
                            .iter()
                            .flat_map(|t| heap_strings[*t].writes_heap.iter().copied())
                            .filter(|parameter| *parameter < arguments.len())
                            .collect(),
                        ..HeapStrings::default()
                    };
                    if matches!(result, Type::List(_) | Type::Box(_))
                        && scoped_string::call_binding(
                            program,
                            function,
                            &block.instructions[position..],
                            result,
                        )
                        .is_none()
                    {
                        push(
                            errors,
                            id,
                            block_id,
                            "List call result must be assigned directly to a whole List local, mutable share local, or direct share parameter",
                        );
                    }
                    if facts.returns_heap
                        && scoped_string::call_binding(
                            program,
                            function,
                            &block.instructions[position..],
                            result,
                        )
                        .is_none()
                        && !scoped_string::owned_aggregate_call_argument(
                            program, function, &taken, block, position, result,
                        )
                    {
                        let message = if matches!(result, Type::String) {
                            "heap String call result must be assigned directly to a whole String local"
                        } else {
                            "String-owning aggregate call result must be assigned directly to a whole local"
                        };
                        push(errors, id, block_id, message);
                    }
                    for parameter in &facts.writes_heap {
                        if arguments
                            .get(*parameter)
                            .and_then(|arg| {
                                scoped_string::direct_share_owner(function, &shares, arg)
                            })
                            .is_none()
                        {
                            push(
                                errors,
                                id,
                                block_id,
                                "heap String replacement requires a direct share of a whole mutable caller local",
                            );
                        }
                    }
                }
            }
        }
    }

    let heap_locals = &heap_strings[id.0 as usize].locals;
    let borrowed_payload_load = |operand: &Operand| {
        let Source::Value(loaded) = operand.source else {
            return false;
        };
        let load_reference = function
            .blocks
            .iter()
            .flat_map(|block| &block.instructions)
            .find(|instruction| instruction.output == Some(loaded))
            .and_then(|instruction| match &instruction.kind {
                InstructionKind::Load { reference } => Some(reference),
                _ => None,
            });
        let Some(Source::Value(address)) = load_reference.map(|reference| reference.source) else {
            return false;
        };
        function
            .blocks
            .iter()
            .flat_map(|block| &block.instructions)
            .find(|instruction| instruction.output == Some(address))
            .is_some_and(|instruction| {
                let InstructionKind::VariantAddr { base, variant, .. } = &instruction.kind else {
                    return false;
                };
                let base_ty = match base.source {
                    Source::Value(value) => function.values.get(value.0 as usize),
                    Source::Local(local) => {
                        function.locals.get(local.0 as usize).map(|local| &local.ty)
                    }
                    Source::Function(_) => None,
                };
                let enum_id = match base_ty {
                    Some(Type::Reference { inner, .. }) => match inner.as_ref() {
                        Type::Enum(id) => *id,
                        _ => return false,
                    },
                    Some(Type::Enum(id)) => *id,
                    _ => return false,
                };
                program
                    .types
                    .get(enum_id.0 as usize)
                    .is_some_and(|definition| {
                        definition.borrow_option_referent().is_some() && *variant == 0
                    })
            })
    };
    let mut report = |block: BlockId, operand: &Operand, escape: bool, captures: bool| {
        if matches!(operand.source, Source::Local(local) if heap_locals.contains(&local))
            && (escape || captures || !matches!(operand.mode, UseMode::Read | UseMode::Borrow))
        {
            push(
                errors,
                id,
                Some(block),
                if matches!(operand.source, Source::Local(local) if matches!(function.locals[local.0 as usize].ty, Type::Struct(_)))
                {
                    "a struct owning a heap String can only move directly into a new local"
                } else if matches!(operand.source, Source::Local(local) if matches!(function.locals[local.0 as usize].ty, Type::Enum(_)))
                {
                    "an enum owning a heap String can only move to an owned destination"
                } else {
                    "heap String requires a whole String destination for moves and a checked loan for reference access"
                },
            );
        }
        if operand_is_read_only(operand, &read_only)
            && (escape || operand.mode != UseMode::Read)
            && !borrowed_payload_load(operand)
        {
            push(
                errors,
                id,
                Some(block),
                "loaded reference value is read-only and cannot be consumed or escape its reference",
            );
        }
    };

    let mut borrowed_payload_extractions: Vec<BlockId> = Vec::new();
    for (index, block) in function.blocks.iter().enumerate() {
        let block_id = BlockId(index as u32);
        let return_capture = scoped_string::return_capture(block);
        let tuple_extractions =
            scoped_string::tuple_destructure_extractions(program, function, block);
        for (position, instruction) in block.instructions.iter().enumerate() {
            match &instruction.kind {
                InstructionKind::Capture(value) => {
                    let returns_owned_tuple = owner_model::owns_string_aggregate(
                        program,
                        function.signature.result.as_ref(),
                    );
                    let feeds_owned_enum_payload = instruction.output.is_some_and(|output| {
                        block.instructions[position + 1..].iter().enumerate().any(|(offset, candidate)| {
                            let InstructionKind::EnumNew { ty, variant, payload } = &candidate.kind else {
                                return false;
                            };
                            (scoped_string::enum_binding(
                                function,
                                &block.instructions[position + 1 + offset..],
                            )
                            .is_some()
                                || matches!(block.terminator.kind,
                                    TerminatorKind::Return(Some(Operand {
                                        source: Source::Value(returned),
                                        mode: UseMode::Consume,
                                        ..
                                    })) if candidate.output == Some(returned)))
                                && payload.iter().enumerate().any(|(field, operand)| {
                                    operand.source == Source::Value(output)
                                        && operand.mode == UseMode::Consume
                                        && program.types.get(ty.0 as usize).is_some_and(|definition|
                                            matches!(&definition.kind, TypeDefKind::Enum { variants }
                                                if variants.get(*variant as usize).is_some_and(|item|
                                                    item.payload.get(field)
                                                        .is_some_and(|payload_ty| owner_model::owns_string_storage(program, payload_ty)))))
                                })
                        })
                    });
                    let feeds_owned_call_argument = instruction.output.is_some_and(|output| {
                        let Source::Local(source) = value.source else {
                            return false;
                        };
                        let Some(source_ty) = function
                            .locals
                            .get(source.0 as usize)
                            .map(|local| &local.ty)
                        else {
                            return false;
                        };
                        block.instructions[position + 1..].iter().any(|candidate| {
                            let InstructionKind::Call { callee, arguments } = &candidate.kind
                            else {
                                return false;
                            };
                            let Some(target) =
                                scoped_string::call_targets(program, function, callee, &taken)
                                    .first()
                                    .and_then(|target| program.functions.get(*target))
                            else {
                                return false;
                            };
                            arguments.iter().zip(&target.signature.parameters).any(
                                |(argument, parameter)| {
                                    argument.source == Source::Value(output)
                                        && argument.mode == UseMode::Consume
                                        && parameter.access == Access::Owned
                                        && parameter.ty == *source_ty
                                        && owner_model::owns_string_aggregate(program, source_ty)
                                },
                            )
                        })
                    });
                    let feeds_owned_array_element = instruction.output.is_some_and(|output| {
                        let Source::Local(source) = value.source else {
                            return false;
                        };
                        let Some(source_ty) = function
                            .locals
                            .get(source.0 as usize)
                            .map(|local| &local.ty)
                        else {
                            return false;
                        };
                        block.instructions[position + 1..].iter().enumerate().any(
                            |(offset, candidate)| {
                                let InstructionKind::ArrayNew {
                                    init: ArrayInit::Elements(elements),
                                } = &candidate.kind
                                else {
                                    return false;
                                };
                                let destination = scoped_string::array_binding(
                                    function,
                                    &block.instructions[position + 1 + offset..],
                                )
                                .is_some()
                                    || matches!(&block.terminator.kind,
                                    TerminatorKind::Return(Some(Operand {
                                        source: Source::Value(returned),
                                        mode: UseMode::Consume,
                                        ..
                                    })) if candidate.output == Some(*returned));
                                destination
                                    && candidate
                                        .output
                                        .and_then(|id| function.values.get(id.0 as usize))
                                        .is_some_and(|ty| {
                                            matches!(ty, Type::Array { element, .. }
                                        if **element == *source_ty
                                            && owner_model::owns_string_storage(program, element))
                                        })
                                    && elements.iter().any(|element| {
                                        element.source == Source::Value(output)
                                            && element.mode == UseMode::Consume
                                    })
                            },
                        )
                    });
                    let feeds_owned_list_push = instruction.output.is_some_and(|output| {
                        let Source::Local(source) = value.source else {
                            return false;
                        };
                        let Some(source_ty) = function
                            .locals
                            .get(source.0 as usize)
                            .map(|local| &local.ty)
                        else {
                            return false;
                        };
                        owner_model::owns_string_storage(program, source_ty)
                            && block.instructions[position + 1..].iter().any(|candidate| {
                                matches!(&candidate.kind, InstructionKind::ListPush { target, value: pushed } | InstructionKind::ListInsert { target, value: pushed, .. }
                                    if pushed.source == Source::Value(output)
                                        && pushed.mode == UseMode::Consume
                                        && function.locals.get(target.0 as usize).is_some_and(|list| {
                                            let list = match &list.ty {
                                                Type::Reference { inner, .. } => inner.as_ref(),
                                                other => other,
                                            };
                                            matches!(list, Type::List(element) | Type::Box(element) if **element == *source_ty)
                                        }))
                            })
                    });
                    if !feeds_owned_enum_payload
                        && !feeds_owned_call_argument
                        && !feeds_owned_array_element
                        && !feeds_owned_list_push
                        && (!return_capture.is_some_and(|(returned, source)| {
                            returned == position && heap_locals.contains(&source)
                        }) || (*function.signature.result != Type::String
                            && !returns_owned_tuple))
                    {
                        report(block_id, value, false, true);
                    }
                }
                InstructionKind::Borrow {
                    owner,
                    access: Access::Share,
                    ..
                } if matches!(owner.source, Source::Local(local) if heap_locals.contains(&local)) =>
                    {}
                InstructionKind::Borrow { owner: value, .. }
                | InstructionKind::Load { reference: value } => {
                    report(block_id, value, false, false)
                }
                InstructionKind::ElementAddr {
                    base,
                    index,
                    access,
                    ..
                } => {
                    // A shared projection of a heap owner is a checked loan
                    // like a borrow; the loan checker orders it.
                    report(block_id, &projection_base(base, *access), false, false);
                    report(block_id, index, false, false);
                }
                InstructionKind::FieldAddr { base, access, .. }
                | InstructionKind::VariantAddr { base, access, .. } => {
                    report(block_id, &projection_base(base, *access), false, false)
                }
                InstructionKind::EnumTag { base } => report(block_id, base, false, false),
                InstructionKind::VariantExtract { base, variant, .. } => {
                    // A non-local base is a temporary. Extracting an owned
                    // String payload is only sound when that temporary owns
                    // its storage: not when it is loaded through a reference
                    // or read out of a field or array element.
                    if let Source::Value(base_value) = base.source {
                        let payload_owns_heap = function
                            .values
                            .get(base_value.0 as usize)
                            .is_some_and(|ty| {
                                owner_model::enum_variant_owns_string_storage(program, ty, *variant)
                            });
                        if payload_owns_heap {
                            let defining = block.instructions[..position]
                                .iter()
                                .enumerate()
                                .find(|(_, candidate)| candidate.output == Some(base_value));
                            let owned_temporary = match defining {
                                Some((index, candidate)) => match &candidate.kind {
                                    InstructionKind::Load { .. } => false,
                                    InstructionKind::Extract { .. } => {
                                        tuple_extractions.contains_key(&index)
                                    }
                                    _ => true,
                                },
                                // Defined in another block: only block parameters
                                // and values the loan analysis marks are possible.
                                None => true,
                            };
                            if !owned_temporary || operand_is_read_only(base, &read_only) {
                                borrowed_payload_extractions.push(block_id);
                            }
                        }
                    }
                    let variant_owns_heap_string = match (&base.source, &instruction.kind) {
                        (Source::Local(local), InstructionKind::VariantExtract { variant, .. }) => {
                            function
                                .locals
                                .get(local.0 as usize)
                                .is_some_and(|binding| {
                                    owner_model::enum_variant_owns_string_storage(
                                        program,
                                        &binding.ty,
                                        *variant,
                                    )
                                })
                        }
                        _ => false,
                    };
                    let extracted_owned_payload = match (base.source, &instruction.kind) {
                        (
                            Source::Local(local),
                            InstructionKind::VariantExtract {
                                variant: variant_index,
                                ..
                            },
                        ) => {
                            let enum_id =
                                function.locals.get(local.0 as usize).and_then(|binding| {
                                    if let Type::Enum(id) = &binding.ty {
                                        Some(*id)
                                    } else {
                                        None
                                    }
                                });
                            enum_id.is_some_and(|enum_id| program.types
                                .get(enum_id.0 as usize).is_some_and(|definition| {
                            matches!(&definition.kind, TypeDefKind::Enum { variants }
                                if variants.get(*variant_index as usize).is_some_and(|declared_variant| {
                                    declared_variant.payload.iter().enumerate().any(|(field, payload_ty)| {
                                        if !owner_model::owns_string_storage(program, payload_ty) {
                                            return false;
                                        }
                                        block.instructions.iter().enumerate().any(|(extract_position, candidate)| {
                                            let InstructionKind::VariantExtract {
                                                base: candidate_base,
                                                variant: candidate_variant,
                                                field: candidate_field,
                                            } = &candidate.kind else {
                                                return false;
                                            };
                                            candidate_base.source == Source::Local(local)
                                                && *candidate_variant == *variant_index
                                                && *candidate_field as usize == field
                                                && candidate.output.is_some_and(|output| {
                                                    // Only statements after the extraction can consume it.
                                                    block.instructions[extract_position + 1..].iter().any(|next| matches!(
                                                        &next.kind,
                                                        InstructionKind::Assign {
                                                            value,
                                                            initialize: true,
                                                            ..
                                                        } if value.source == Source::Value(output)
                                                            && value.mode == UseMode::Consume
                                                    ))
                                                })
                                        })
                                    })
                                }))
                                }))
                        }
                        _ => false,
                    };
                    let final_extract_consumes_owner = base.mode == UseMode::Consume
                        || (matches!(base.source, Source::Local(local)
                        if block.instructions[position + 1..].iter().any(|later| {
                            matches!(&later.kind,
                                InstructionKind::VariantExtract { base: later_base, .. }
                                    if later_base.source == Source::Local(local)
                                        && later_base.mode == UseMode::Consume)
                        })));
                    // A non-owning variant contains no heap descriptor to
                    // transfer, even when its enum's other variants own one.
                    // Matching that branch therefore retires the enum shell
                    // without requiring a String destination.
                    let transferred = !variant_owns_heap_string
                        || extracted_owned_payload
                        || (final_extract_consumes_owner
                        && instruction.output.is_some_and(|output| {
                            function.values.get(output.0 as usize)
                                .is_some_and(|ty| owner_model::owns_string_storage(program, ty))
                                && block.instructions[position + 1..].iter()
                                    .find(|next| !matches!(next.kind,
                                        InstructionKind::EndStringLocal { .. }
                                            | InstructionKind::EndListLocal { .. }
                                            | InstructionKind::EndStructLocal { .. }))
                                    .is_some_and(|next| matches!(&next.kind,
                                        InstructionKind::Assign { value, initialize: true, .. }
                                            if value.source == Source::Value(instruction.output.unwrap())
                                                && value.mode == UseMode::Consume))
                        }));
                    if !transferred {
                        report(block_id, base, false, false);
                    }
                }
                InstructionKind::Extract { base, .. } => {
                    if !tuple_extractions.contains_key(&position) {
                        report(block_id, base, true, false);
                    }
                }
                InstructionKind::StructNew { ty, fields } => {
                    let struct_fields = program.types.get(ty.0 as usize).and_then(|definition| {
                        match &definition.kind {
                            TypeDefKind::Struct { fields } => Some(fields),
                            TypeDefKind::Enum { .. } => None,
                        }
                    });
                    // Tuples and admitted nominal owners may hold owners moved in
                    // from named locals (nested structs, arrays of owners).
                    let enclosing_owner =
                        owner_model::is_string_owner_transport(&program.types, &Type::Struct(*ty))
                            || program.types.get(ty.0 as usize).is_some_and(|definition| {
                                definition.path.module.as_slice() == ["\0tuple"]
                                    || definition.error_ancestry.is_some()
                            });
                    for (index, field) in fields.iter().enumerate() {
                        let direct_string_move = field.mode == UseMode::Consume
                            && matches!(field.source, Source::Local(local)
                                if function.locals.get(local.0 as usize)
                                    .is_some_and(|local| matches!(local.ty, Type::String | Type::List(_) | Type::Box(_))));
                        let nested_owner_move = field.mode == UseMode::Consume
                            && struct_fields
                                .and_then(|fields| fields.get(index))
                                .is_some_and(|definition| {
                                    let mut element = &definition.ty;
                                    while let Type::Array { element: inner, .. } = element {
                                        element = inner;
                                    }
                                    let is_array = element != &definition.ty;
                                    let admitted_element = match element {
                                        Type::String => is_array && enclosing_owner,
                                        Type::Struct(nested) => {
                                            let nested_is_tuple =
                                                program.types.get(nested.0 as usize).is_some_and(
                                                    |d| d.path.module.as_slice() == ["\0tuple"],
                                                );
                                            (!is_array
                                                && owner_model::tuple_owns_string(
                                                    program, nested.0,
                                                ))
                                                || (enclosing_owner
                                                    && !(is_array && nested_is_tuple)
                                                    && owner_model::is_string_owner_transport(
                                                        &program.types,
                                                        element,
                                                    ))
                                        }
                                        _ => false,
                                    };
                                    admitted_element
                                        && matches!(field.source, Source::Local(local)
                                                if function.locals.get(local.0 as usize)
                                                    .is_some_and(|local| local.ty == definition.ty))
                                });
                        let enum_owner_move = field.mode == UseMode::Consume
                            && struct_fields
                                .and_then(|fields| fields.get(index))
                                .is_some_and(|definition| {
                                    matches!(definition.ty, Type::Enum(_))
                                        && owner_model::owns_string_storage(program, &definition.ty)
                                        && matches!(field.source, Source::Local(local)
                                            if function.locals.get(local.0 as usize)
                                                .is_some_and(|local| local.ty == definition.ty))
                                });
                        if !direct_string_move && !nested_owner_move && !enum_owner_move {
                            report(block_id, field, true, false);
                        }
                    }
                }
                InstructionKind::EnumNew { payload, .. } => {
                    let owned_enum_destination =
                        scoped_string::enum_binding(function, &block.instructions[position..])
                            .is_some()
                            || instruction.output.is_some_and(|output| {
                                matches!(&block.terminator.kind,
                                TerminatorKind::Return(Some(Operand {
                                    source: Source::Value(returned),
                                    mode: UseMode::Consume,
                                    ..
                                })) if *returned == output)
                            });
                    if !instruction.output.is_some_and(|value| {
                        heap_strings[id.0 as usize].approved_ok.contains(&value)
                    }) {
                        for operand in payload {
                            let transferred_owned_payload = owned_enum_destination
                                && operand.mode == UseMode::Consume
                                && matches!(operand.source, Source::Local(local)
                                    if function.locals.get(local.0 as usize).is_some_and(|binding|
                                        binding.ty == Type::String
                                            || owner_model::owns_string_aggregate(program, &binding.ty)));
                            if !transferred_owned_payload {
                                report(block_id, operand, true, false);
                            }
                        }
                    }
                }
                InstructionKind::ArrayNew { init } => {
                    if let ArrayInit::Elements(elements) = init {
                        let destination =
                            scoped_string::array_binding(function, &block.instructions[position..])
                                .is_some()
                                || instruction.output.is_some_and(|output| {
                                    matches!(&block.terminator.kind,
                                    TerminatorKind::Return(Some(Operand {
                                        source: Source::Value(returned),
                                        mode: UseMode::Consume,
                                        ..
                                    })) if *returned == output)
                                });
                        let element_ty = instruction
                            .output
                            .and_then(|output| function.values.get(output.0 as usize))
                            .and_then(|ty| match ty {
                                Type::Array { element, .. } => Some(element.as_ref()),
                                _ => None,
                            });
                        for element in elements {
                            let moved_owner = destination
                                && element.mode == UseMode::Consume
                                && element_ty.is_some_and(|ty| {
                                    owner_model::owns_string_storage(program, ty)
                                        && matches!(element.source, Source::Local(local)
                                            if function.locals.get(local.0 as usize)
                                                .is_some_and(|binding| binding.ty == *ty))
                                });
                            if !moved_owner {
                                report(block_id, element, true, false);
                            }
                        }
                    }
                }
                InstructionKind::SwapPlaces { left, right } => {
                    report(block_id, left, false, false);
                    report(block_id, right, false, false);
                }
                InstructionKind::Store { reference, value } => {
                    report(block_id, reference, false, false);
                    if scoped_string::string_share_parameter(function, reference).is_none() {
                        report(block_id, value, true, false);
                    }
                }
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
                    report(block_id, source, false, false);
                    report(block_id, offset, false, false);
                }
                InstructionKind::StringSlice { source, start, end }
                | InstructionKind::StringView {
                    source, start, end, ..
                } => {
                    report(block_id, source, false, false);
                    report(block_id, start, false, false);
                    report(block_id, end, false, false);
                }
                InstructionKind::StringSearch {
                    source,
                    needle,
                    start,
                    ..
                } => {
                    report(block_id, source, false, false);
                    report(block_id, needle, false, false);
                    if let Some(start) = start {
                        report(block_id, start, false, false);
                    }
                }
                InstructionKind::ListClear { .. } | InstructionKind::ListPop { .. } => {}
                InstructionKind::ListRemove { index, .. } => {
                    report(block_id, index, false, false);
                }
                InstructionKind::ListPush { target, value }
                | InstructionKind::ListInsert { target, value, .. } => {
                    if let InstructionKind::ListInsert { index, .. } = &instruction.kind {
                        report(block_id, index, false, false);
                    }
                    // An owner element moves into the list: a consumed local of
                    // the element type (or a captured one, checked above).
                    let moved_owner = value.mode == UseMode::Consume
                        && matches!(value.source, Source::Local(local)
                        if function.locals.get(local.0 as usize).is_some_and(|binding|
                            owner_model::owns_string_storage(program, &binding.ty)
                                && function.locals.get(target.0 as usize).is_some_and(|list| {
                                    let list = match &list.ty {
                                        Type::Reference { inner, .. } => inner.as_ref(),
                                        other => other,
                                    };
                                    matches!(list, Type::List(element) | Type::Box(element) if **element == binding.ty)
                                })));
                    if !moved_owner {
                        report(block_id, value, false, false)
                    }
                }
                InstructionKind::ListLen { source }
                | InstructionKind::Copy { source }
                | InstructionKind::StringLen { source } => {
                    report(block_id, source, false, false);
                }
                InstructionKind::Unary { operand, .. } => report(block_id, operand, false, false),
                InstructionKind::Cast { value, .. } | InstructionKind::CharFromU32 { value } => {
                    report(block_id, value, false, false)
                }
                InstructionKind::Binary { left, right, .. } => {
                    report(block_id, left, false, false);
                    report(block_id, right, false, false);
                }
                InstructionKind::Assign {
                    target,
                    value,
                    initialize,
                } => {
                    if scoped_string::local_move_source(function, *target, value, *initialize)
                        .or_else(|| {
                            scoped_string::struct_move_source(function, *target, value, *initialize)
                        })
                        .or_else(|| {
                            scoped_string::array_move_source(function, *target, value, *initialize)
                        })
                        .is_none()
                    {
                        report(block_id, value, !borrowed_payload_load(value), false);
                    }
                }
                InstructionKind::InitConcatString { strings, .. }
                | InstructionKind::StringEquals { strings } => {
                    for source in strings {
                        report(block_id, source, false, false);
                    }
                }
                InstructionKind::AppendString { owner, suffix } => {
                    report(block_id, owner, false, false);
                    report(block_id, suffix, false, false);
                }
                InstructionKind::InitInterpolatedString { parts, .. } => {
                    for part in parts {
                        if let InterpolationPart::Value(source)
                        | InterpolationPart::FormattedValue(source, _) = part
                        {
                            report(block_id, source, false, false);
                        }
                    }
                }
                InstructionKind::Call { callee, arguments } => {
                    // Calling a loaded function value only reads it.
                    report(block_id, callee, false, false);
                    for (index, argument) in arguments.iter().enumerate() {
                        let targets =
                            scoped_string::call_targets(program, function, callee, &taken);
                        if scoped_string::owned_call_transfers(
                            program, &targets, callee, index, argument,
                        )
                        .is_empty()
                        {
                            report(block_id, argument, true, false);
                        }
                    }
                }
                InstructionKind::ClosureNew { captures, .. } => {
                    for capture in captures {
                        report(block_id, capture, false, false);
                    }
                }
                InstructionKind::ClosureOwned { env, .. } => {
                    report(block_id, env, false, false);
                }
                InstructionKind::EmptyList
                | InstructionKind::DropLocal { .. }
                | InstructionKind::Assert { .. }
                | InstructionKind::EndListLocal { .. }
                | InstructionKind::Constant(_)
                | InstructionKind::EndStructLocal { .. }
                | InstructionKind::ReplaceStringField { .. }
                | InstructionKind::EndStringLocal { .. } => {}
            }
        }
        match &block.terminator.kind {
            TerminatorKind::Goto(edge) => {
                for argument in &edge.arguments {
                    report(block_id, argument, false, true);
                }
            }
            TerminatorKind::Branch {
                condition,
                then_edge,
                else_edge,
            } => {
                report(block_id, condition, false, false);
                for edge in [then_edge, else_edge] {
                    for argument in &edge.arguments {
                        report(block_id, argument, false, true);
                    }
                }
            }
            TerminatorKind::Switch {
                tag,
                targets,
                default,
                ..
            } => {
                report(block_id, tag, false, false);
                for edge in targets.iter().map(|(_, edge)| edge).chain(default) {
                    for argument in &edge.arguments {
                        report(block_id, argument, false, true);
                    }
                }
            }
            TerminatorKind::Return(Some(value)) => {
                let tuple_move = owner_model::is_string_owner_transport(
                    &program.types,
                    function.signature.result.as_ref(),
                ) && matches!(value.source, Source::Local(_))
                    && value.mode == UseMode::Consume;
                if !tuple_move {
                    report(block_id, value, true, false);
                }
            }
            TerminatorKind::Return(None) | TerminatorKind::Unreachable => {}
        }
    }
    for block in borrowed_payload_extractions {
        push(
            errors,
            id,
            Some(block),
            "a heap String payload cannot be extracted from borrowed, field or array-element storage",
        );
    }
}

fn operand_is_read_only(operand: &Operand, read_only: &[bool]) -> bool {
    matches!(operand.source, Source::Value(value) if read_only.get(value.0 as usize) == Some(&true))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn empty_program_is_structurally_valid() {
        assert_eq!(Program::default().validate(), Ok(()));
    }

    #[test]
    fn canonical_paths_keep_module_boundaries() {
        let a = CanonicalFunction {
            package: "demo".into(),
            module: vec!["math".into(), "vector".into()],
            name: "length".into(),
        };
        let b = CanonicalFunction {
            package: "demo".into(),
            module: vec!["math_vector".into()],
            name: "length".into(),
        };
        assert_ne!(a, b);
    }
}
