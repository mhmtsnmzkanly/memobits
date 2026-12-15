//! Validate lexical heap String ownership and cleanup across CFG edges.

use crate::heap_strings::patterns::{
    array_move_source, direct_string_tuple_return, return_capture, string_destination,
    struct_move_source, tuple_destructure_extractions,
};
use crate::heap_strings::HeapStrings;
use crate::ids::{FunctionId, LocalId, HOST_IMPORT_MODULE};
use crate::inst::{InstructionKind, TerminatorKind};
use crate::ops::{Source, UseMode};
use crate::owner_model::{
    enum_variant_owns_string_storage, owns_string_aggregate, owns_string_storage,
};
use crate::program::{Function, Program, ValidationError};
use crate::types::{Type, TypeDefKind};
use crate::validate::push;
use std::collections::{HashSet, VecDeque};

pub(super) fn validate(
    program: &Program,
    function: &Function,
    id: FunctionId,
    facts: &[HeapStrings],
    errors: &mut Vec<ValidationError>,
) {
    // Host import declarations have no Memobits body. Owned String parameters
    // and results are consumed or produced by the runtime ABI bridge, so the
    // source-body scope checker has no locals to discharge here.
    if function
        .path
        .module
        .first()
        .is_some_and(|module| module == HOST_IMPORT_MODULE)
    {
        return;
    }
    let mut locals = facts[id.0 as usize].locals.clone();
    let list_local = |id: LocalId| {
        function
            .locals
            .get(id.0 as usize)
            .is_some_and(|local| matches!(local.ty, Type::List(_) | Type::Box(_)))
    };
    let struct_local = |id: LocalId| {
        function
            .locals
            .get(id.0 as usize)
            .is_some_and(|local| owns_string_aggregate(program, &local.ty))
    };
    locals.extend(
        function
            .locals
            .iter()
            .enumerate()
            .filter_map(|(index, local)| {
                matches!(local.ty, Type::List(_) | Type::Box(_)).then_some(LocalId(index as u32))
            }),
    );
    if locals.is_empty() || function.entry.0 as usize >= function.blocks.len() {
        return;
    }
    let mut entries: Vec<Option<HashSet<LocalId>>> = vec![None; function.blocks.len()];
    entries[function.entry.0 as usize] = Some(
        function
            .parameter_locals
            .iter()
            .copied()
            .filter(|local| locals.contains(local))
            .collect(),
    );
    let mut pending = VecDeque::from([function.entry]);
    while let Some(block_id) = pending.pop_front() {
        let block = &function.blocks[block_id.0 as usize];
        // A moved binding remains in lexical scope. The separate move checker
        // tracks availability, and the descriptor tracks who owns the block.
        let mut in_scope = entries[block_id.0 as usize].clone().unwrap();
        let tuple_extractions = tuple_destructure_extractions(program, function, block);
        for (position, instruction) in block.instructions.iter().enumerate() {
            let initialized = match &instruction.kind {
                InstructionKind::InitConcatString { target, .. }
                | InstructionKind::InitInterpolatedString { target, .. } => Some(*target),
                InstructionKind::Extract { base, .. }
                    if tuple_extractions.contains_key(&position)
                        && base.mode == UseMode::Consume =>
                {
                    if let Source::Local(source) = base.source {
                        if locals.contains(&source) && !in_scope.remove(&source) {
                            push(
                                errors,
                                id,
                                Some(block_id),
                                "tuple source owner is unavailable at final destructuring",
                            );
                        }
                    }
                    None
                }
                InstructionKind::VariantExtract { base, .. } if base.mode == UseMode::Consume => {
                    if let Source::Local(source) = base.source {
                        let owns_payload = match &instruction.kind {
                            InstructionKind::VariantExtract { variant, .. } => function
                                .locals
                                .get(source.0 as usize)
                                .is_some_and(|binding| {
                                    enum_variant_owns_string_storage(program, &binding.ty, *variant)
                                }),
                            _ => false,
                        };
                        if locals.contains(&source) && !in_scope.remove(&source) && owns_payload {
                            push(
                                errors,
                                id,
                                Some(block_id),
                                "enum source owner is unavailable at consuming extraction",
                            );
                        }
                    }
                    None
                }
                InstructionKind::Assign {
                    target,
                    value,
                    initialize,
                } if locals.contains(target) => {
                    let source_outside_scope = matches!(value.source, Source::Local(source)
                        if locals.contains(&source) && !in_scope.contains(&source));
                    // Parameter cells already exist. Only a same-type consuming
                    // local move may replace an owned aggregate parameter.
                    let invalid_parameter_write = struct_local(*target)
                        && function.parameter_locals.contains(target)
                        && struct_move_source(function, *target, value, *initialize).is_none()
                        && array_move_source(function, *target, value, *initialize).is_none();
                    if invalid_parameter_write
                        || (!list_local(*target)
                            && !struct_local(*target)
                            && !string_destination(function, *target, *initialize))
                        || (struct_local(*target)
                            && !initialize
                            && !function
                                .locals
                                .get(target.0 as usize)
                                .is_some_and(|local| local.mutable))
                        || source_outside_scope
                        || (!initialize && !in_scope.contains(target))
                    {
                        let message = if list_local(*target) {
                            "List move requires a source local in scope"
                        } else if struct_local(*target) {
                            "a struct owning a heap String requires a new local binding"
                        } else {
                            "heap String assignment requires a whole local in scope or a new binding"
                        };
                        push(errors, id, Some(block_id), message);
                    }
                    initialize.then_some(*target)
                }
                InstructionKind::ReplaceStringField { target, value, .. } => {
                    let outside_scope =
                        |local| locals.contains(&local) && !in_scope.contains(&local);
                    if outside_scope(*target)
                        || matches!(value.source, Source::Local(source) if outside_scope(source))
                    {
                        push(
                            errors,
                            id,
                            Some(block_id),
                            "String field replacement outside the local's scope",
                        );
                    }
                    None
                }
                InstructionKind::ListPush { target, .. }
                | InstructionKind::ListPop { target }
                | InstructionKind::ListClear { target }
                | InstructionKind::ListReserve { target, .. }
                | InstructionKind::ListTryReserve { target, .. }
                | InstructionKind::ListShrink { target }
                | InstructionKind::ListRemove { target, .. }
                | InstructionKind::ListInsert { target, .. }
                    if list_local(*target) && !in_scope.contains(target) =>
                {
                    push(
                        errors,
                        id,
                        Some(block_id),
                        "List mutation outside the local's scope",
                    );
                    None
                }
                InstructionKind::DropLocal { value } => {
                    if matches!(value.source, Source::Local(local)
                        if locals.contains(&local) && !in_scope.contains(&local))
                    {
                        push(errors, id, Some(block_id), "drop outside the local's scope");
                    }
                    None
                }
                InstructionKind::EndStringLocal { local }
                | InstructionKind::EndListLocal { local }
                | InstructionKind::EndStructLocal { local }
                    if locals.contains(local) =>
                {
                    if !in_scope.remove(local) {
                        push(
                            errors,
                            id,
                            Some(block_id),
                            if list_local(*local) {
                                "List local ends outside its scope"
                            } else if struct_local(*local) {
                                "struct local ends outside its scope"
                            } else {
                                "heap String local ends outside its scope"
                            },
                        );
                    }
                    None
                }
                _ => None,
            };
            if initialized.is_some_and(|target| !in_scope.insert(target)) {
                push(
                    errors,
                    id,
                    Some(block_id),
                    "owned local initialized while still in scope",
                );
            }
        }
        if matches!(block.terminator.kind, TerminatorKind::Return(_)) {
            if let Some((_, source)) = return_capture(block) {
                in_scope.remove(&source);
            }
            if let Some(source) = direct_string_tuple_return(program, function, block) {
                in_scope.remove(&source);
            }
        }
        if matches!(block.terminator.kind, TerminatorKind::Return(_)) && !in_scope.is_empty() {
            push(
                errors,
                id,
                Some(block_id),
                if in_scope.iter().any(|local| list_local(*local)) {
                    "return leaves a List local in scope"
                } else if in_scope.iter().any(|local| struct_local(*local)) {
                    "return leaves a struct owning a heap String in scope"
                } else {
                    "return leaves a heap String local in scope"
                },
            );
        }
        let switch_owner = match &block.terminator.kind {
            TerminatorKind::Switch { tag, targets, .. } => {
                let tag_value = match tag.source {
                    Source::Value(value) => Some(value),
                    _ => None,
                };
                tag_value.and_then(|tag_value| {
                    block.instructions.iter().find_map(|instruction| {
                        if instruction.output != Some(tag_value) {
                            return None;
                        }
                        let InstructionKind::EnumTag { base } = &instruction.kind else {
                            return None;
                        };
                        let Source::Local(local) = base.source else {
                            return None;
                        };
                        let Some(Type::Enum(enum_id)) = function
                            .locals
                            .get(local.0 as usize)
                            .map(|binding| &binding.ty)
                        else {
                            return None;
                        };
                        Some((local, *enum_id, targets.clone()))
                    })
                })
            }
            _ => None,
        };
        for edge in block.terminator.kind.edges() {
            let mut edge_scope = in_scope.clone();
            if let Some((owner, enum_id, targets)) = &switch_owner {
                if locals.contains(owner) {
                    if let Some((variant_index, _)) = targets
                        .iter()
                        .find(|(_, variant_edge)| variant_edge.target == edge.target)
                    {
                        let variant_owns_string = program
                            .types
                            .get(enum_id.0 as usize)
                            .is_some_and(|definition| {
                                matches!(&definition.kind, TypeDefKind::Enum { variants }
                                    if variants.get(*variant_index as usize).is_some_and(|variant|
                                        variant.payload.iter().any(|ty|
                                            owns_string_storage(program, ty))))
                            });
                        if !variant_owns_string {
                            edge_scope.remove(owner);
                        }
                    }
                }
            }
            let Some(entry) = entries.get_mut(edge.target.0 as usize) else {
                continue;
            };
            match entry {
                Some(incoming) if *incoming != edge_scope => {
                    push(
                        errors,
                        id,
                        Some(block_id),
                        "owned local scopes differ at a control-flow join",
                    );
                }
                Some(_) => {}
                None => {
                    *entry = Some(edge_scope);
                    pending.push_back(edge.target);
                }
            }
        }
    }
}
