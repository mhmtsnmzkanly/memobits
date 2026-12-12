use crate::ids::{BlockId, FunctionId, LocalId};
use crate::inst::{Instruction, InstructionKind};
use crate::ops::{Source, UseMode};
use crate::program::{Function, Program, ValidationError};
use crate::types::{Access, EntryOutcome, Primitive, Type, TypeDefKind};
use crate::validate::{operand_type, push};

pub(super) fn validate(
    program: &Program,
    function: &Function,
    instruction: &Instruction,
    out: Option<&Type>,
    errors: &mut Vec<ValidationError>,
    id: FunctionId,
    block: BlockId,
) {
    match &instruction.kind {
        InstructionKind::EmptyList => {
            if !matches!(out, Some(Type::List(_) | Type::Box(_))) {
                push(
                    errors,
                    id,
                    Some(block),
                    "empty List requires a List or Box output",
                );
            }
        }
        InstructionKind::EndListLocal { local } => {
            if instruction.output.is_some()
                || !function
                    .locals
                    .get(local.0 as usize)
                    .is_some_and(|entry| matches!(entry.ty, Type::List(_) | Type::Box(_)))
            {
                push(
                    errors,
                    id,
                    Some(block),
                    "List scope exit requires a List local and no output",
                );
            }
        }
        InstructionKind::ListClear { target } | InstructionKind::ListShrink { target } => {
            if mutable_list_element(function, *target).is_none() || instruction.output.is_some() {
                push(
                    errors,
                    id,
                    Some(block),
                    "List mutation requires a mutable owner or share and no output",
                );
            }
        }
        InstructionKind::ListReserve { target, additional } => {
            let count = operand_type(program, function, additional, errors, id, block);
            if mutable_list_element(function, *target).is_none()
                || count != Some(Type::Primitive(Primitive::U32))
                || additional.mode != UseMode::Read
                || instruction.output.is_some()
            {
                push(
                    errors,
                    id,
                    Some(block),
                    "List reserve requires a mutable owner or share, u32 count, and no output",
                );
            }
        }
        InstructionKind::ListTryReserve { target, additional } => {
            let count = operand_type(program, function, additional, errors, id, block);
            if mutable_list_element(function, *target).is_none()
                || count != Some(Type::Primitive(Primitive::U32))
                || additional.mode != UseMode::Read
                || out != Some(&Type::Primitive(Primitive::Bool))
            {
                push(
                    errors,
                    id,
                    Some(block),
                    "List try_reserve requires a mutable owner or share, u32 count, and bool output",
                );
            }
        }
        InstructionKind::ListPop { target } => {
            if !option_matches(
                program,
                mutable_list_element(function, *target).as_ref(),
                out,
            ) {
                push(
                    errors,
                    id,
                    Some(block),
                    "List pop requires a mutable owner or share and matching Option output",
                );
            }
        }
        InstructionKind::ListPush { target, value } => {
            let actual = operand_type(program, function, value, errors, id, block);
            let receiver = mutable_list_element(function, *target);
            let owned_element = receiver
                .as_ref()
                .is_some_and(|element| !element.is_scalar());
            let expected_mode = if owned_element {
                UseMode::Consume
            } else {
                UseMode::Read
            };
            if receiver != actual
                || receiver.is_none()
                || instruction.output.is_some()
                || value.mode != expected_mode
            {
                push(
                    errors,
                    id,
                    Some(block),
                    "List push requires a mutable owner or share and a matching element",
                );
            }
        }
        InstructionKind::ListRemove { target, index } => {
            let index_ty = operand_type(program, function, index, errors, id, block);
            let receiver = mutable_list_only_element(function, *target);
            if receiver.is_none()
                || index_ty != Some(Type::Primitive(Primitive::U32))
                || index.mode != UseMode::Read
                || receiver.as_ref() != out
            {
                push(
                    errors,
                    id,
                    Some(block),
                    "List remove requires a mutable List owner or share, a u32 index, and matching element output",
                );
            }
        }
        InstructionKind::ListInsert {
            target,
            index,
            value,
        } => {
            let index_ty = operand_type(program, function, index, errors, id, block);
            let actual = operand_type(program, function, value, errors, id, block);
            let receiver = mutable_list_only_element(function, *target);
            let owned_element = receiver
                .as_ref()
                .is_some_and(|element| !element.is_scalar());
            let expected_mode = if owned_element {
                UseMode::Consume
            } else {
                UseMode::Read
            };
            if receiver.is_none()
                || index_ty != Some(Type::Primitive(Primitive::U32))
                || index.mode != UseMode::Read
                || receiver != actual
                || instruction.output.is_some()
                || value.mode != expected_mode
            {
                push(
                    errors,
                    id,
                    Some(block),
                    "List insert requires a mutable List owner or share, a u32 index, and a matching element",
                );
            }
        }
        InstructionKind::ListGet { source, index } => {
            let input = operand_type(program, function, source, errors, id, block);
            let index_type = operand_type(program, function, index, errors, id, block);
            let element = input.as_ref().and_then(list_read_element);
            let valid_output = element.as_ref().is_some_and(Type::is_scalar)
                && option_matches(program, element.as_ref(), out);
            if !matches!(source.source, Source::Local(_))
                || source.mode != UseMode::Read
                || index.mode != UseMode::Read
                || index_type != Some(Type::Primitive(Primitive::U32))
                || !valid_output
            {
                push(
                    errors,
                    id,
                    Some(block),
                    "List get requires a local read, u32 index, and matching Option output",
                );
            }
        }
        InstructionKind::ListRead { source, index } => {
            let input = operand_type(program, function, source, errors, id, block);
            let index_type = operand_type(program, function, index, errors, id, block);
            let element = match input {
                Some(Type::Reference {
                    access: Access::Borrow,
                    inner,
                }) => list_read_element(&inner),
                _ => None,
            };
            if source.mode != UseMode::Read
                || index.mode != UseMode::Read
                || index_type != Some(Type::Primitive(Primitive::U32))
                || !element.as_ref().is_some_and(Type::is_scalar)
                || element.as_ref() != out
            {
                push(
                    errors,
                    id,
                    Some(block),
                    "List read requires a borrowed List, u32 index, and matching element output",
                );
            }
        }
        InstructionKind::CollectionSearch {
            source,
            value,
            return_index,
        } => {
            let input = operand_type(program, function, source, errors, id, block);
            let needle = operand_type(program, function, value, errors, id, block);
            let element = match input {
                Some(Type::Reference {
                    access: Access::Borrow,
                    inner,
                }) => match *inner {
                    Type::Array { element, .. } => match *element {
                        Type::Primitive(kind) if kind != Primitive::Unit => Some(kind),
                        _ => None,
                    },
                    Type::List(element) => match *element {
                        Type::Primitive(kind) if kind != Primitive::Unit => Some(kind),
                        _ => None,
                    },
                    _ => None,
                },
                _ => None,
            };
            let valid_output = if *return_index {
                option_matches(program, Some(&Type::Primitive(Primitive::U32)), out)
            } else {
                out == Some(&Type::Primitive(Primitive::Bool))
            };
            if source.mode != UseMode::Read
                || value.mode != UseMode::Read
                || element.is_none()
                || element.map(Type::Primitive) != needle
                || !valid_output
            {
                push(
                    errors,
                    id,
                    Some(block),
                    "collection search requires a borrowed primitive collection, matching scalar value, and the corresponding bool or u32? output",
                );
            }
        }
        InstructionKind::ListLen { source } | InstructionKind::ListCapacity { source } => {
            let input = operand_type(program, function, source, errors, id, block);
            if input.as_ref().and_then(list_read_element).is_none()
                || (!matches!(source.source, Source::Local(_))
                    && !matches!(input, Some(Type::Reference { .. })))
                || source.mode != UseMode::Read
                || out != Some(&Type::Primitive(Primitive::U32))
            {
                push(
                    errors,
                    id,
                    Some(block),
                    "List length requires a local or reference read and u32 output",
                );
            }
        }
        _ => unreachable!("handled by another instruction validator"),
    }
}

/// A List read accepts an owner or a read-only reference to its descriptor.
fn list_read_element(ty: &Type) -> Option<Type> {
    match ty {
        Type::List(element) => Some(element.as_ref().clone()),
        Type::Reference {
            access: Access::Borrow | Access::Share,
            inner,
        } => match inner.as_ref() {
            Type::List(element) => Some(element.as_ref().clone()),
            _ => None,
        },
        _ => None,
    }
}

/// The element of a List or Box owner slot, or of a reference to one.
fn slot_element(ty: &Type) -> Option<Type> {
    match ty {
        Type::Box(element) => Some(element.as_ref().clone()),
        Type::Reference {
            access: Access::Borrow | Access::Share,
            inner,
        } if matches!(inner.as_ref(), Type::Box(_)) => slot_element(inner),
        other => list_read_element(other),
    }
}

fn mutable_list_element(function: &Function, target: LocalId) -> Option<Type> {
    let local = function.locals.get(target.0 as usize)?;
    match &local.ty {
        Type::List(element) | Type::Box(element) if local.mutable => Some(element.as_ref().clone()),
        Type::Reference {
            access: Access::Share,
            inner,
        } if local.mutable || function.parameter_locals.contains(&target) => slot_element(inner),
        _ => None,
    }
}

fn mutable_list_only_element(function: &Function, target: LocalId) -> Option<Type> {
    let local = function.locals.get(target.0 as usize)?;
    match &local.ty {
        Type::List(element) if local.mutable => Some(element.as_ref().clone()),
        Type::Reference {
            access: Access::Share,
            inner,
        } if local.mutable || function.parameter_locals.contains(&target) => match inner.as_ref() {
            Type::List(element) => Some(element.as_ref().clone()),
            _ => None,
        },
        _ => None,
    }
}

/// `output` is the `T?` enum whose `Some` payload is exactly `element`.
fn option_matches(program: &Program, element: Option<&Type>, output: Option<&Type>) -> bool {
    match (element, output) {
        (Some(element), Some(Type::Enum(option))) => program
            .types
            .get(option.0 as usize)
            .is_some_and(|definition| {
                definition.path.name.ends_with('?')
                    && definition.error_ancestry.is_none()
                    && matches!(definition.entry_outcome, None | Some(EntryOutcome::Option))
                    && matches!(&definition.kind, TypeDefKind::Enum { variants }
                        if matches!(&variants[..], [some, none]
                            if some.name == "Some" && some.payload == [element.clone()]
                                && none.name == "None" && none.payload.is_empty()))
            }),
        _ => false,
    }
}
