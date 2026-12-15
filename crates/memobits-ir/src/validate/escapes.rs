use crate::heap_strings::patterns::{
    array_binding, array_move_source, call_binding, call_targets, direct_share_owner, enum_binding,
    local_move_source, owned_aggregate_call_argument, owned_call_transfers, return_capture,
    share_borrows, share_write_root, string_share_parameter, struct_move_source,
    tuple_destructure_extractions,
};
use crate::heap_strings::HeapStrings;
use crate::ids::{BlockId, FunctionId, LocalId, TypeId};
use crate::inst::{Instruction, InstructionKind, Terminator, TerminatorKind};
use crate::ops::{ArrayInit, Operand, Source, UseMode};
use crate::owner_model;
use crate::program::{Block, Function, Program, ValidationError};
use crate::types::{Access, Type, TypeDefKind};
use crate::validate::{is_host_import, output_type, push};
use std::collections::{HashMap, HashSet};

pub(super) fn validate_operand_escapes(
    program: &Program,
    function: &Function,
    id: FunctionId,
    heap_strings: &[HeapStrings],
    errors: &mut Vec<ValidationError>,
) {
    let taken = program.address_taken();
    let read_only = compute_read_only_values(function);
    let shares = share_borrows(function);

    validate_call_and_capture_shapes(program, function, id, heap_strings, &taken, &shares, errors);

    let mut checker = EscapeChecker {
        program,
        function,
        id,
        heap_strings,
        taken: &taken,
        read_only,
        errors,
        borrowed_payload_extractions: Vec::new(),
    };
    checker.check_function();
}

/// Compute read-only provenance for values originating from `Load` and
/// propagated through `Capture` and CFG block parameters.
fn compute_read_only_values(function: &Function) -> Vec<bool> {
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
            for edge in block.terminator.kind.edges() {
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
    read_only
}

/// Validate direct-return, capture-destination, UTF-8 result matching,
/// closure capture shares, and call-result binding rules.
fn validate_call_and_capture_shapes(
    program: &Program,
    function: &Function,
    id: FunctionId,
    heap_strings: &[HeapStrings],
    taken: &[(usize, usize)],
    shares: &HashMap<crate::ids::ValueId, Source>,
    errors: &mut Vec<ValidationError>,
) {
    for (index, block) in function.blocks.iter().enumerate() {
        let block_id = Some(BlockId(index as u32));
        let list_return = return_capture(block).filter(|(_, source)| {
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
                    // Declared parameters are checked at each Call below.
                    // Only the trailing capture parameters have owners here.
                    let Some(offset) = parameter.checked_sub(declared) else {
                        continue;
                    };
                    if captures
                        .get(offset)
                        .and_then(|capture| direct_share_owner(function, shares, capture))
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
                let targets = call_targets(program, function, callee, taken);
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
                        && call_binding(program, function, &block.instructions[position..], result)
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
                        && call_binding(program, function, &block.instructions[position..], result)
                            .is_none()
                        && !owned_aggregate_call_argument(
                            program, function, taken, block, position, result,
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
                            .and_then(|arg| share_write_root(function, arg))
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
}

struct EscapeChecker<'a> {
    program: &'a Program,
    function: &'a Function,
    id: FunctionId,
    heap_strings: &'a [HeapStrings],
    taken: &'a [(usize, usize)],
    read_only: Vec<bool>,
    errors: &'a mut Vec<ValidationError>,
    borrowed_payload_extractions: Vec<BlockId>,
}

impl EscapeChecker<'_> {
    fn heap_locals(&self) -> &HashSet<LocalId> {
        &self.heap_strings[self.id.0 as usize].locals
    }

    fn check_function(&mut self) {
        for (index, block) in self.function.blocks.iter().enumerate() {
            self.check_block(BlockId(index as u32), block);
        }
        for block in self.borrowed_payload_extractions.drain(..) {
            push(
                self.errors,
                self.id,
                Some(block),
                "a heap String payload cannot be extracted from borrowed, field or array-element storage",
            );
        }
    }

    fn check_block(&mut self, block_id: BlockId, block: &Block) {
        let return_capture = return_capture(block);
        let tuple_extractions = tuple_destructure_extractions(self.program, self.function, block);

        for (position, instruction) in block.instructions.iter().enumerate() {
            match &instruction.kind {
                InstructionKind::Capture(value) => {
                    self.check_capture(
                        block_id,
                        block,
                        position,
                        instruction,
                        value,
                        return_capture,
                    );
                }
                InstructionKind::Borrow {
                    owner,
                    access: Access::Share,
                    ..
                } if matches!(owner.source, Source::Local(local) if self.heap_locals().contains(&local)) =>
                    {}
                InstructionKind::ElementAddr {
                    base,
                    index,
                    access,
                    ..
                } => {
                    // A shared projection of a heap owner is a checked loan
                    // like a borrow; the loan checker orders it.
                    self.report(block_id, &projection_base(base, *access), false, false);
                    self.report(block_id, index, false, false);
                }
                InstructionKind::FieldAddr { base, access, .. }
                | InstructionKind::VariantAddr { base, access, .. } => {
                    self.report(block_id, &projection_base(base, *access), false, false);
                }
                InstructionKind::VariantExtract { base, variant, .. } => {
                    self.check_variant_extract(
                        block_id,
                        block,
                        position,
                        instruction,
                        base,
                        *variant,
                        &tuple_extractions,
                    );
                }
                InstructionKind::Extract { base, .. } => {
                    if !tuple_extractions.contains_key(&position) {
                        self.report(block_id, base, true, false);
                    }
                }
                InstructionKind::StructNew { ty, fields } => {
                    self.check_struct_new(block_id, *ty, fields);
                }
                InstructionKind::EnumNew { payload, .. } => {
                    self.check_enum_new(block_id, block, position, instruction, payload);
                }
                InstructionKind::ArrayNew { init } => {
                    self.check_array_new(block_id, block, position, instruction, init);
                }
                InstructionKind::Store { reference, value } => {
                    self.report(block_id, reference, false, false);
                    if string_share_parameter(self.function, reference).is_none() {
                        self.report(block_id, value, true, false);
                    }
                }
                InstructionKind::ListPush { target, value }
                | InstructionKind::ListInsert { target, value, .. } => {
                    self.check_list_push(block_id, instruction, *target, value);
                }
                InstructionKind::Assign {
                    target,
                    value,
                    initialize,
                } => {
                    if local_move_source(self.function, *target, value, *initialize)
                        .or_else(|| struct_move_source(self.function, *target, value, *initialize))
                        .or_else(|| array_move_source(self.function, *target, value, *initialize))
                        .is_none()
                    {
                        self.report(
                            block_id,
                            value,
                            !self.is_borrowed_payload_load(value),
                            false,
                        );
                    }
                }
                InstructionKind::Call { callee, arguments } => {
                    // Calling a loaded function value only reads it.
                    self.report(block_id, callee, false, false);
                    let targets = call_targets(self.program, self.function, callee, self.taken);
                    for (index, argument) in arguments.iter().enumerate() {
                        if owned_call_transfers(self.program, &targets, callee, index, argument)
                            .is_empty()
                        {
                            self.report(block_id, argument, true, false);
                        }
                    }
                }
                InstructionKind::EmptyList
                | InstructionKind::DropLocal { .. }
                | InstructionKind::Assert { .. }
                | InstructionKind::EndListLocal { .. }
                | InstructionKind::Constant(_)
                | InstructionKind::EndStructLocal { .. }
                | InstructionKind::ReplaceStringField { .. }
                | InstructionKind::EndStringLocal { .. } => {}
                other => other.for_each_operand(|operand| {
                    self.report(block_id, operand, false, false);
                }),
            }
        }
        self.check_terminator(block_id, &block.terminator);
    }

    fn check_capture(
        &mut self,
        block_id: BlockId,
        block: &Block,
        position: usize,
        instruction: &Instruction,
        value: &Operand,
        return_capture: Option<(usize, LocalId)>,
    ) {
        let returns_owned_tuple = owner_model::owns_string_aggregate(
            self.program,
            self.function.signature.result.as_ref(),
        );
        let feeds_owned_enum_payload = instruction.output.is_some_and(|output| {
            block.instructions[position + 1..]
                .iter()
                .enumerate()
                .any(|(offset, candidate)| {
                    let InstructionKind::EnumNew {
                        ty,
                        variant,
                        payload,
                    } = &candidate.kind
                    else {
                        return false;
                    };
                    (enum_binding(self.function, &block.instructions[position + 1 + offset..])
                        .is_some()
                        || matches!(
                            block.terminator.kind,
                            TerminatorKind::Return(Some(Operand {
                                source: Source::Value(returned),
                                mode: UseMode::Consume,
                                ..
                            })) if candidate.output == Some(returned)
                        ))
                        && payload.iter().enumerate().any(|(field, operand)| {
                            operand.source == Source::Value(output)
                                && operand.mode == UseMode::Consume
                                && self.program.types.get(ty.0 as usize).is_some_and(|definition| {
                                    matches!(&definition.kind, TypeDefKind::Enum { variants }
                                        if variants.get(*variant as usize).is_some_and(|item|
                                            item.payload.get(field).is_some_and(|payload_ty| {
                                                owner_model::owns_string_storage(self.program, payload_ty)
                                            })))
                                })
                        })
                })
        });
        let feeds_owned_call_argument = instruction.output.is_some_and(|output| {
            let Source::Local(source) = value.source else {
                return false;
            };
            let Some(source_ty) = self
                .function
                .locals
                .get(source.0 as usize)
                .map(|local| &local.ty)
            else {
                return false;
            };
            block.instructions[position + 1..].iter().any(|candidate| {
                let InstructionKind::Call { callee, arguments } = &candidate.kind else {
                    return false;
                };
                let Some(target) = call_targets(self.program, self.function, callee, self.taken)
                    .first()
                    .and_then(|target| self.program.functions.get(*target))
                else {
                    return false;
                };
                arguments
                    .iter()
                    .zip(&target.signature.parameters)
                    .any(|(argument, parameter)| {
                        argument.source == Source::Value(output)
                            && argument.mode == UseMode::Consume
                            && parameter.access == Access::Owned
                            && parameter.ty == *source_ty
                            && owner_model::owns_string_aggregate(self.program, source_ty)
                    })
            })
        });
        let feeds_owned_array_element = instruction.output.is_some_and(|output| {
            let Source::Local(source) = value.source else {
                return false;
            };
            let Some(source_ty) = self
                .function
                .locals
                .get(source.0 as usize)
                .map(|local| &local.ty)
            else {
                return false;
            };
            block.instructions[position + 1..]
                .iter()
                .enumerate()
                .any(|(offset, candidate)| {
                    let InstructionKind::ArrayNew {
                        init: ArrayInit::Elements(elements),
                    } = &candidate.kind
                    else {
                        return false;
                    };
                    let destination =
                        array_binding(self.function, &block.instructions[position + 1 + offset..])
                            .is_some()
                            || matches!(
                                &block.terminator.kind,
                                TerminatorKind::Return(Some(Operand {
                                    source: Source::Value(returned),
                                    mode: UseMode::Consume,
                                    ..
                                })) if candidate.output == Some(*returned)
                            );
                    destination
                        && candidate
                            .output
                            .and_then(|id| self.function.values.get(id.0 as usize))
                            .is_some_and(|ty| {
                                matches!(
                                    ty,
                                    Type::Array { element, .. }
                                        if **element == *source_ty
                                            && owner_model::owns_string_storage(self.program, element)
                                )
                            })
                        && elements.iter().any(|element| {
                            element.source == Source::Value(output)
                                && element.mode == UseMode::Consume
                        })
                })
        });
        let feeds_owned_list_push = instruction.output.is_some_and(|output| {
            let Source::Local(source) = value.source else {
                return false;
            };
            let Some(source_ty) = self
                .function
                .locals
                .get(source.0 as usize)
                .map(|local| &local.ty)
            else {
                return false;
            };
            owner_model::owns_string_storage(self.program, source_ty)
                && block.instructions[position + 1..].iter().any(|candidate| {
                    matches!(
                        &candidate.kind,
                        InstructionKind::ListPush { target, value: pushed }
                            | InstructionKind::ListInsert { target, value: pushed, .. }
                            if pushed.source == Source::Value(output)
                                && pushed.mode == UseMode::Consume
                                && self.function.locals.get(target.0 as usize).is_some_and(|list| {
                                    let list = match &list.ty {
                                        Type::Reference { inner, .. } => inner.as_ref(),
                                        other => other,
                                    };
                                    matches!(
                                        list,
                                        Type::List(element) | Type::Box(element) if **element == *source_ty
                                    )
                                })
                    )
                })
        });
        if !feeds_owned_enum_payload
            && !feeds_owned_call_argument
            && !feeds_owned_array_element
            && !feeds_owned_list_push
            && (!return_capture.is_some_and(|(returned, source)| {
                returned == position && self.heap_locals().contains(&source)
            }) || (*self.function.signature.result != Type::String && !returns_owned_tuple))
        {
            self.report(block_id, value, false, true);
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn check_variant_extract(
        &mut self,
        block_id: BlockId,
        block: &Block,
        position: usize,
        instruction: &Instruction,
        base: &Operand,
        variant: u32,
        tuple_extractions: &HashMap<usize, (LocalId, LocalId, u32)>,
    ) {
        // A non-local base is a temporary. Extracting an owned
        // String payload is only sound when that temporary owns
        // its storage: not when it is loaded through a reference
        // or read out of a field or array element.
        if let Source::Value(base_value) = base.source {
            let payload_owns_heap =
                self.function
                    .values
                    .get(base_value.0 as usize)
                    .is_some_and(|ty| {
                        owner_model::enum_variant_owns_string_storage(self.program, ty, variant)
                    });
            if payload_owns_heap {
                let defining = block.instructions[..position]
                    .iter()
                    .enumerate()
                    .find(|(_, candidate)| candidate.output == Some(base_value));
                let owned_temporary = match defining {
                    Some((index, candidate)) => match &candidate.kind {
                        InstructionKind::Load { .. } => false,
                        InstructionKind::Extract { .. } => tuple_extractions.contains_key(&index),
                        _ => true,
                    },
                    // Defined in another block: only block parameters
                    // and values the loan analysis marks are possible.
                    None => true,
                };
                if !owned_temporary || operand_is_read_only(base, &self.read_only) {
                    self.borrowed_payload_extractions.push(block_id);
                }
            }
        }
        let variant_owns_heap_string = match base.source {
            Source::Local(local) => {
                self.function
                    .locals
                    .get(local.0 as usize)
                    .is_some_and(|binding| {
                        owner_model::enum_variant_owns_string_storage(
                            self.program,
                            &binding.ty,
                            variant,
                        )
                    })
            }
            _ => false,
        };
        let extracted_owned_payload = match base.source {
            Source::Local(local) => {
                let enum_id = self
                    .function
                    .locals
                    .get(local.0 as usize)
                    .and_then(|binding| match &binding.ty {
                        Type::Enum(id) => Some(*id),
                        _ => None,
                    });
                enum_id.is_some_and(|enum_id| {
                    self.program.types.get(enum_id.0 as usize).is_some_and(|definition| {
                        matches!(&definition.kind, TypeDefKind::Enum { variants }
                            if variants.get(variant as usize).is_some_and(|declared_variant| {
                                declared_variant.payload.iter().enumerate().any(|(field, payload_ty)| {
                                    if !owner_model::owns_string_storage(self.program, payload_ty) {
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
                                            && *candidate_variant == variant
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
                    })
                })
            }
            _ => false,
        };
        let final_extract_consumes_owner = base.mode == UseMode::Consume
            || matches!(base.source, Source::Local(local)
            if block.instructions[position + 1..].iter().any(|later| {
                matches!(
                    &later.kind,
                    InstructionKind::VariantExtract { base: later_base, .. }
                        if later_base.source == Source::Local(local)
                            && later_base.mode == UseMode::Consume
                )
            }));
        // A non-owning variant contains no heap descriptor to
        // transfer, even when its enum's other variants own one.
        // Matching that branch therefore retires the enum shell
        // without requiring a String destination.
        let transferred = !variant_owns_heap_string
            || extracted_owned_payload
            || (final_extract_consumes_owner
                && instruction.output.is_some_and(|output| {
                    self.function
                        .values
                        .get(output.0 as usize)
                        .is_some_and(|ty| owner_model::owns_string_storage(self.program, ty))
                        && block.instructions[position + 1..]
                            .iter()
                            .find(|next| !next.kind.is_cleanup())
                            .is_some_and(|next| {
                                matches!(
                                    &next.kind,
                                    InstructionKind::Assign {
                                        value,
                                        initialize: true,
                                        ..
                                    } if value.source == Source::Value(output)
                                        && value.mode == UseMode::Consume
                                )
                            })
                }));
        if !transferred {
            self.report(block_id, base, false, false);
        }
    }

    fn check_struct_new(&mut self, block_id: BlockId, ty: TypeId, fields: &[Operand]) {
        let struct_fields = self
            .program
            .types
            .get(ty.0 as usize)
            .and_then(|definition| match &definition.kind {
                TypeDefKind::Struct { fields } => Some(fields),
                TypeDefKind::Enum { .. } => None,
            });
        // Tuples and admitted nominal owners may hold owners moved in
        // from named locals (nested structs, arrays of owners).
        let enclosing_owner =
            owner_model::is_string_owner_transport(&self.program.types, &Type::Struct(ty))
                || self
                    .program
                    .types
                    .get(ty.0 as usize)
                    .is_some_and(|definition| {
                        definition.path.module.as_slice() == ["\0tuple"]
                            || definition.error_ancestry.is_some()
                    });
        for (index, field) in fields.iter().enumerate() {
            let direct_string_move = field.mode == UseMode::Consume
                && matches!(field.source, Source::Local(local)
                if self.function.locals.get(local.0 as usize).is_some_and(|local| {
                    matches!(local.ty, Type::String | Type::List(_) | Type::Box(_))
                }));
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
                            Type::String | Type::List(_) => is_array && enclosing_owner,
                            Type::Struct(nested) => {
                                let nested_is_tuple = self
                                    .program
                                    .types
                                    .get(nested.0 as usize)
                                    .is_some_and(|d| d.path.module.as_slice() == ["\0tuple"]);
                                (!is_array
                                    && owner_model::tuple_owns_string(self.program, nested.0))
                                    || (enclosing_owner
                                        && !(is_array && nested_is_tuple)
                                        && owner_model::is_string_owner_transport(
                                            &self.program.types,
                                            element,
                                        ))
                            }
                            _ => false,
                        };
                        admitted_element
                            && matches!(field.source, Source::Local(local)
                                if self.function.locals.get(local.0 as usize)
                                    .is_some_and(|local| local.ty == definition.ty))
                    });
            let enum_owner_move = field.mode == UseMode::Consume
                && struct_fields
                    .and_then(|fields| fields.get(index))
                    .is_some_and(|definition| {
                        matches!(definition.ty, Type::Enum(_))
                            && owner_model::owns_string_storage(self.program, &definition.ty)
                            && matches!(field.source, Source::Local(local)
                                if self.function.locals.get(local.0 as usize)
                                    .is_some_and(|local| local.ty == definition.ty))
                    });
            if !direct_string_move && !nested_owner_move && !enum_owner_move {
                self.report(block_id, field, true, false);
            }
        }
    }

    fn check_enum_new(
        &mut self,
        block_id: BlockId,
        block: &Block,
        position: usize,
        instruction: &Instruction,
        payload: &[Operand],
    ) {
        let owned_enum_destination = enum_binding(self.function, &block.instructions[position..])
            .is_some()
            || instruction.output.is_some_and(|output| {
                matches!(
                    &block.terminator.kind,
                    TerminatorKind::Return(Some(Operand {
                        source: Source::Value(returned),
                        mode: UseMode::Consume,
                        ..
                    })) if *returned == output
                )
            });
        if !instruction.output.is_some_and(|value| {
            self.heap_strings[self.id.0 as usize]
                .approved_ok
                .contains(&value)
        }) {
            for operand in payload {
                let transferred_owned_payload = owned_enum_destination
                    && operand.mode == UseMode::Consume
                    && matches!(operand.source, Source::Local(local)
                    if self.function.locals.get(local.0 as usize).is_some_and(|binding| {
                        binding.ty == Type::String
                            || owner_model::owns_string_aggregate(self.program, &binding.ty)
                    }));
                if !transferred_owned_payload {
                    self.report(block_id, operand, true, false);
                }
            }
        }
    }

    fn check_array_new(
        &mut self,
        block_id: BlockId,
        block: &Block,
        position: usize,
        instruction: &Instruction,
        init: &ArrayInit,
    ) {
        if let ArrayInit::Elements(elements) = init {
            let destination = array_binding(self.function, &block.instructions[position..])
                .is_some()
                || instruction.output.is_some_and(|output| {
                    matches!(
                        &block.terminator.kind,
                        TerminatorKind::Return(Some(Operand {
                            source: Source::Value(returned),
                            mode: UseMode::Consume,
                            ..
                        })) if *returned == output
                    )
                });
            let element_ty = instruction
                .output
                .and_then(|output| self.function.values.get(output.0 as usize))
                .and_then(|ty| match ty {
                    Type::Array { element, .. } => Some(element.as_ref()),
                    _ => None,
                });
            for element in elements {
                let moved_owner = destination
                    && element.mode == UseMode::Consume
                    && element_ty.is_some_and(|ty| {
                        owner_model::owns_string_storage(self.program, ty)
                            && matches!(element.source, Source::Local(local)
                                if self.function.locals.get(local.0 as usize)
                                    .is_some_and(|binding| binding.ty == *ty))
                    });
                if !moved_owner {
                    self.report(block_id, element, true, false);
                }
            }
        }
    }

    fn check_list_push(
        &mut self,
        block_id: BlockId,
        instruction: &Instruction,
        target: LocalId,
        value: &Operand,
    ) {
        if let InstructionKind::ListInsert { index, .. } = &instruction.kind {
            self.report(block_id, index, false, false);
        }
        // An owner element moves into the list: a consumed local of
        // the element type (or a captured one, checked above).
        let moved_owner = value.mode == UseMode::Consume
            && matches!(value.source, Source::Local(local)
            if self.function.locals.get(local.0 as usize).is_some_and(|binding| {
                owner_model::owns_string_storage(self.program, &binding.ty)
                    && self.function.locals.get(target.0 as usize).is_some_and(|list| {
                        let list = match &list.ty {
                            Type::Reference { inner, .. } => inner.as_ref(),
                            other => other,
                        };
                        matches!(
                            list,
                            Type::List(element) | Type::Box(element) if **element == binding.ty
                        )
                    })
            }));
        if !moved_owner {
            self.report(block_id, value, false, false);
        }
    }

    fn check_terminator(&mut self, block_id: BlockId, terminator: &Terminator) {
        match &terminator.kind {
            TerminatorKind::Goto(edge) => {
                for argument in &edge.arguments {
                    self.report(block_id, argument, false, true);
                }
            }
            TerminatorKind::Branch {
                condition,
                then_edge,
                else_edge,
            } => {
                self.report(block_id, condition, false, false);
                for edge in [then_edge, else_edge] {
                    for argument in &edge.arguments {
                        self.report(block_id, argument, false, true);
                    }
                }
            }
            TerminatorKind::Switch {
                tag,
                targets,
                default,
                ..
            } => {
                self.report(block_id, tag, false, false);
                for edge in targets.iter().map(|(_, edge)| edge).chain(default) {
                    for argument in &edge.arguments {
                        self.report(block_id, argument, false, true);
                    }
                }
            }
            TerminatorKind::Return(Some(value)) => {
                let tuple_move = owner_model::is_string_owner_transport(
                    &self.program.types,
                    self.function.signature.result.as_ref(),
                ) && matches!(value.source, Source::Local(_))
                    && value.mode == UseMode::Consume;
                if !tuple_move {
                    self.report(block_id, value, true, false);
                }
            }
            TerminatorKind::Return(None) | TerminatorKind::Unreachable => {}
        }
    }

    fn is_borrowed_payload_load(&self, operand: &Operand) -> bool {
        let Source::Value(loaded) = operand.source else {
            return false;
        };
        let load_reference = self
            .function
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
        self.function
            .blocks
            .iter()
            .flat_map(|block| &block.instructions)
            .find(|instruction| instruction.output == Some(address))
            .is_some_and(|instruction| {
                let InstructionKind::VariantAddr { base, variant, .. } = &instruction.kind else {
                    return false;
                };
                let base_ty = match base.source {
                    Source::Value(value) => self.function.values.get(value.0 as usize),
                    Source::Local(local) => self
                        .function
                        .locals
                        .get(local.0 as usize)
                        .map(|local| &local.ty),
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
                self.program
                    .types
                    .get(enum_id.0 as usize)
                    .is_some_and(|definition| {
                        definition.borrow_option_referent().is_some() && *variant == 0
                    })
            })
    }

    fn report(&mut self, block: BlockId, operand: &Operand, escape: bool, captures: bool) {
        if matches!(operand.source, Source::Local(local) if self.heap_locals().contains(&local))
            && (escape || captures || !matches!(operand.mode, UseMode::Read | UseMode::Borrow))
        {
            push(
                self.errors,
                self.id,
                Some(block),
                if matches!(operand.source, Source::Local(local) if matches!(self.function.locals[local.0 as usize].ty, Type::Struct(_)))
                {
                    "a struct owning a heap String can only move directly into a new local"
                } else if matches!(operand.source, Source::Local(local) if matches!(self.function.locals[local.0 as usize].ty, Type::Enum(_)))
                {
                    "an enum owning a heap String can only move to an owned destination"
                } else {
                    "heap String requires a whole String destination for moves and a checked loan for reference access"
                },
            );
        }
        if operand_is_read_only(operand, &self.read_only)
            && (escape || operand.mode != UseMode::Read)
            && !self.is_borrowed_payload_load(operand)
        {
            push(
                self.errors,
                self.id,
                Some(block),
                "loaded reference value is read-only and cannot be consumed or escape its reference",
            );
        }
    }
}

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

fn operand_is_read_only(operand: &Operand, read_only: &[bool]) -> bool {
    matches!(operand.source, Source::Value(value) if read_only.get(value.0 as usize) == Some(&true))
}
