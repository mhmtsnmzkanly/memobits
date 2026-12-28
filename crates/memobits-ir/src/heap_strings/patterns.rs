use super::move_initialization;
use crate::ids::{FunctionId, LocalId, ValueId};
use crate::inst::{Instruction, InstructionKind, TerminatorKind};
use crate::ops::{Operand, Source, UseMode};
use crate::owner_model::{owns_string_aggregate, owns_string_storage, tuple_owns_string};
use crate::program::{Block, Function, LocalKind, Program};
use crate::types::{Access, EntryOutcome, Type, TypeDef, TypeDefKind};
use std::collections::HashMap;

/// A heap Result may cross only argument cleanup, consuming initializations
/// for the match, and extraction of its String into the success arm's local.
pub(super) fn immediate_result_match(
    program: &Program,
    function: &Function,
    block: &Block,
    position: usize,
) -> Option<LocalId> {
    let producer = block.instructions.get(position)?;
    let result = producer.output?;
    let Type::Enum(ty) = function.values.get(result.0 as usize)? else {
        return None;
    };
    let definition = program.types.get(ty.0 as usize)?;
    if !matches!(definition.entry_outcome, Some(EntryOutcome::Result))
        || !matches!(&definition.kind, TypeDefKind::Enum { variants }
            if variants.first().is_some_and(|ok| ok.payload == [Type::String]))
    {
        return None;
    }

    let mut after = block.instructions[position + 1..].iter();
    let first = if matches!(producer.kind, InstructionKind::Call { .. }) {
        after.find(|inst| !is_cleanup(inst))?
    } else {
        after.next()?
    };
    let binding = move_initialization(first, Source::Value(result))?;
    let next = after.next()?;
    let (cell, tag) = if let Some(cell) = move_initialization(next, Source::Local(binding)) {
        if binding == cell {
            return None;
        }
        (cell, after.next()?)
    } else {
        (binding, next)
    };
    if after.next().is_some()
        || !matches!(&tag.kind, InstructionKind::EnumTag { base }
        if base.source == Source::Local(cell) && base.mode == UseMode::Read)
    {
        return None;
    }
    let TerminatorKind::Switch {
        tag: selector,
        ty: switched,
        targets,
        default: None,
    } = &block.terminator.kind
    else {
        return None;
    };
    if switched != ty || selector.source != Source::Value(tag.output?) {
        return None;
    }
    let [(first, first_edge), (second, second_edge)] = targets.as_slice() else {
        return None;
    };
    if first_edge.target == second_edge.target
        || !first_edge.arguments.is_empty()
        || !second_edge.arguments.is_empty()
    {
        return None;
    }
    let success = match (*first, *second) {
        (0, 1) => first_edge,
        (1, 0) => second_edge,
        _ => return None,
    };
    let arm = function.blocks.get(success.target.0 as usize)?;
    let [extract, init, ..] = arm.instructions.as_slice() else {
        return None;
    };
    if !matches!(&extract.kind, InstructionKind::VariantExtract { base, variant: 0, field: 0 }
        if base.source == Source::Local(cell) && base.mode == UseMode::Consume)
    {
        return None;
    }
    let target = move_initialization(init, Source::Value(extract.output?))?;
    if function
        .locals
        .get(target.0 as usize)
        .is_some_and(|local| local.kind == LocalKind::DiscardedMatchPayload)
    {
        return None;
    }
    string_destination(function, target, true).then_some(target)
}

/// A heap replacement may write directly through an incoming String share.
pub(crate) fn string_share_parameter(function: &Function, reference: &Operand) -> Option<usize> {
    let Source::Local(local) = reference.source else {
        return None;
    };
    let position = function
        .parameter_locals
        .iter()
        .position(|id| *id == local)?;
    let parameter = function.signature.parameters.get(position)?;
    (reference.mode == UseMode::Share
        && parameter.access == Access::Share
        && parameter.ty == Type::String)
        .then_some(position)
}

/// Follow projections and named shares back to the owner or share parameter.
/// A local loan stores an address. A write through it can introduce heap
/// storage into the referent, never into the loan's own slot.
pub(super) fn swap_root(
    function: &Function,
    reference: &Operand,
) -> Option<(LocalId, Option<usize>)> {
    let mut source = reference.source;
    // Unchecked IR can contain cyclic addresses. A valid path visits each
    // value and local at most once.
    for _ in 0..function.values.len().saturating_add(function.locals.len()) {
        match source {
            Source::Local(local) => {
                let parameter = function
                    .parameter_locals
                    .iter()
                    .position(|id| *id == local)
                    .filter(|position| {
                        function
                            .signature
                            .parameters
                            .get(*position)
                            .is_some_and(|parameter| parameter.access == Access::Share)
                    });
                if parameter.is_none()
                    && matches!(
                        function.locals.get(local.0 as usize)?.ty,
                        Type::Reference {
                            access: Access::Share,
                            ..
                        }
                    )
                {
                    // Source reference handles cannot be rebound. Do not
                    // choose an arbitrary initializer on malformed IR.
                    let mut assignments = function
                        .blocks
                        .iter()
                        .flat_map(|block| &block.instructions)
                        .filter_map(|inst| match &inst.kind {
                            InstructionKind::Assign {
                                target,
                                value,
                                initialize,
                            } if *target == local => Some((*initialize, value.source)),
                            _ => None,
                        });
                    let (true, origin) = assignments.next()? else {
                        return None;
                    };
                    if assignments.next().is_some() {
                        return None;
                    }
                    source = origin;
                    continue;
                }
                return Some((local, parameter));
            }
            Source::Value(value) => {
                let producer = function
                    .blocks
                    .iter()
                    .flat_map(|block| &block.instructions)
                    .find(|inst| inst.output == Some(value))?;
                source = match &producer.kind {
                    InstructionKind::Borrow { owner, .. } => owner.source,
                    InstructionKind::ElementAddr { base, .. }
                    | InstructionKind::FieldAddr { base, .. }
                    | InstructionKind::VariantAddr { base, .. } => base.source,
                    _ => return None,
                };
            }
            Source::Function(_) => return None,
        }
    }
    None
}

pub(crate) fn share_borrows(function: &Function) -> HashMap<ValueId, Source> {
    function
        .blocks
        .iter()
        .flat_map(|block| &block.instructions)
        .filter_map(|inst| match inst.kind {
            InstructionKind::Borrow {
                owner,
                access: Access::Share,
                ..
            } => Some((inst.output?, owner.source)),
            _ => None,
        })
        .collect()
}

/// Resolve a whole capture to an owned local or forwarded share parameter. Lowering
/// emits the explicit share and a reborrow for the parameter.
pub(crate) fn direct_share_owner(
    function: &Function,
    shares: &HashMap<ValueId, Source>,
    argument: &Operand,
) -> Option<(LocalId, Option<usize>)> {
    if argument.mode != UseMode::Share {
        return None;
    }
    let source = match &argument.source {
        Source::Value(value) => shares.get(value)?,
        Source::Local(_) => &argument.source,
        _ => return None,
    };
    let owner = match source {
        Source::Value(base) => shares.get(base)?,
        source => source,
    };
    let Source::Local(local) = owner else {
        return None;
    };
    if let Some(index) = function.parameter_locals.iter().position(|id| id == local) {
        if function.signature.parameters.get(index)?.access == Access::Share {
            return Some((*local, Some(index)));
        }
    }
    let binding = function.locals.get(local.0 as usize)?;
    if !binding.mutable {
        return None;
    }
    // A scoped closure capturing a named share writes through the same
    // address as a direct helper taking that handle.
    if matches!(
        binding.ty,
        Type::Reference {
            access: Access::Share,
            ..
        }
    ) {
        return share_write_root(function, argument);
    }
    if matches!(argument.source, Source::Local(_)) {
        return None;
    }
    matches!(
        binding.ty,
        Type::String
            | Type::Struct(_)
            | Type::Array { .. }
            | Type::List(_)
            | Type::Box(_)
            | Type::Enum(_)
    )
    .then_some((*local, None))
}

/// Resolve a writable call argument to its owning local or forwarded share.
pub(crate) fn share_write_root(
    function: &Function,
    argument: &Operand,
) -> Option<(LocalId, Option<usize>)> {
    if argument.mode != UseMode::Share {
        return None;
    }
    let (local, parameter) = swap_root(function, argument)?;
    if parameter.is_some() {
        return Some((local, parameter));
    }
    // A mutable by-value parameter is a callee-owned local. A loan can
    // replace its contents but cannot make it a caller-side write.
    let binding = function.locals.get(local.0 as usize)?;
    if let Some(index) = function.parameter_locals.iter().position(|id| *id == local) {
        if function.signature.parameters.get(index)?.access != Access::Owned {
            return None;
        }
    }
    binding.mutable.then_some((local, None))
}

/// Capture the outgoing descriptor before any lexical cleanup runs. This
/// temporary can only feed the return at the end of the same block. Final
/// iteration-loan reads may follow the capture before cleanup.
pub(crate) fn return_capture(block: &Block) -> Option<(usize, LocalId)> {
    let TerminatorKind::Return(Some(Operand {
        source: Source::Value(result),
        mode: UseMode::Consume,
        ..
    })) = block.terminator.kind
    else {
        return None;
    };
    let (position, instruction) =
        block
            .instructions
            .iter()
            .enumerate()
            .rev()
            .find(|(_, inst)| {
                !is_cleanup(inst)
                    && !matches!(
                        inst.kind,
                        InstructionKind::Borrow {
                            access: Access::Borrow,
                            ..
                        }
                    )
            })?;
    let InstructionKind::Capture(Operand {
        source: Source::Local(source),
        mode: UseMode::Consume,
        ..
    }) = instruction.kind
    else {
        return None;
    };
    (instruction.output == Some(result)).then_some((position, source))
}

/// Find a direct call result assigned to a permitted local after argument cleanup.
pub(crate) fn call_binding(
    program: &Program,
    function: &Function,
    instructions: &[Instruction],
    result: &Type,
) -> Option<(usize, LocalId)> {
    let [call, after @ ..] = instructions else {
        return None;
    };
    let InstructionKind::Call { callee, .. } = &call.kind else {
        return None;
    };
    // An indirect call has no single callee (`usize::MAX`); callers that need
    // one go through `call_targets`.
    let callee = match callee.source {
        Source::Function(callee) => callee.0 as usize,
        _ => usize::MAX,
    };
    let output = call.output?;
    let destination = &after.iter().find(|inst| !is_cleanup(inst))?.kind;
    let (target, value) = match destination {
        InstructionKind::Assign {
            target,
            value,
            initialize,
        } => {
            let permitted = match result {
                Type::String => string_destination(function, *target, *initialize),
                Type::List(_) | Type::Box(_) => {
                    (!initialize || !function.parameter_locals.contains(target))
                        && function.locals.get(target.0 as usize).is_some_and(|local| {
                            &local.ty == result && (*initialize || local.mutable)
                        })
                }
                ty if owns_string_aggregate(program, ty) => {
                    *initialize
                        && value.mode == UseMode::Consume
                        && !function.parameter_locals.contains(target)
                        && function
                            .locals
                            .get(target.0 as usize)
                            .is_some_and(|local| local.ty == *result)
                }
                _ => false,
            };
            if !permitted {
                return None;
            }
            (*target, value)
        }
        InstructionKind::Store { reference, value } => {
            (list_share_destination(function, reference, result)?, value)
        }
        _ => return None,
    };
    (value.source == Source::Value(output) && value.mode == UseMode::Consume)
        .then_some((callee, target))
}

fn operand_type_in(function: &Function, source: Source) -> Option<&Type> {
    match source {
        Source::Local(local) => function.locals.get(local.0 as usize).map(|local| &local.ty),
        Source::Value(value) => function.values.get(value.0 as usize),
        Source::Function(_) => None,
    }
}

/// The functions a call can reach: its direct target, or for a call through a
/// function value every address-taken function of the same signature.
pub(crate) fn call_targets(
    program: &Program,
    function: &Function,
    callee: &Operand,
    taken: &[(usize, usize)],
) -> Vec<usize> {
    match callee.source {
        Source::Function(target) => program
            .functions
            .get(target.0 as usize)
            .map(|_| target.0 as usize)
            .into_iter()
            .collect(),
        source => match operand_type_in(function, source) {
            Some(Type::Function(signature)) => taken
                .iter()
                .copied()
                .filter(|(target, captures)| {
                    program.functions.get(*target).is_some_and(|candidate| {
                        program.declared_parameters(*target, *captures)
                            == Some(signature.parameters.as_slice())
                            && candidate.signature.result == signature.result
                    })
                })
                .map(|(target, _)| target)
                .collect(),
            _ => Vec::new(),
        },
    }
}

/// `owned_call_transfer` for every function the call can reach.
pub(crate) fn owned_call_transfers(
    program: &Program,
    targets: &[usize],
    callee: &Operand,
    position: usize,
    source: &Operand,
) -> Vec<(LocalId, usize, LocalId)> {
    targets
        .iter()
        .filter_map(|target| {
            let synthetic = Operand {
                source: Source::Function(FunctionId(*target as u32)),
                ..*callee
            };
            owned_call_transfer(program, &synthetic, position, source)
        })
        .collect()
}

pub(super) fn call_binding_result(
    program: &Program,
    function: &Function,
    callee: &Operand,
    instructions: &[Instruction],
) -> Option<(usize, LocalId)> {
    let result = match callee.source {
        Source::Function(callee_id) => program
            .functions
            .get(callee_id.0 as usize)?
            .signature
            .result
            .as_ref(),
        _ => match operand_type_in(function, callee.source)? {
            Type::Function(signature) => signature.result.as_ref(),
            _ => return None,
        },
    };
    if !matches!(result, Type::String) && !owns_string_aggregate(program, result) {
        return None;
    }
    call_binding(program, function, instructions, result)
}

pub(crate) fn enum_binding(function: &Function, instructions: &[Instruction]) -> Option<LocalId> {
    let [constructor, after @ ..] = instructions else {
        return None;
    };
    let output = constructor.output?;
    if !matches!(
        constructor.kind,
        InstructionKind::EnumNew { .. } | InstructionKind::StringSlice { .. }
    ) {
        return None;
    }
    let InstructionKind::Assign {
        target,
        value,
        initialize: true,
    } = &after.iter().find(|inst| !is_cleanup(inst))?.kind
    else {
        return None;
    };
    (matches!(function.locals.get(target.0 as usize)?.ty, Type::Enum(_))
        && value.source == Source::Value(output)
        && value.mode == UseMode::Consume)
        .then_some(*target)
}

pub(crate) fn array_binding(function: &Function, instructions: &[Instruction]) -> Option<LocalId> {
    let [constructor, after @ ..] = instructions else {
        return None;
    };
    let output = constructor.output?;
    if !matches!(constructor.kind, InstructionKind::ArrayNew { .. }) {
        return None;
    }
    // A mutable array local may also be reassigned from a new array value.
    let InstructionKind::Assign {
        target,
        value,
        initialize,
    } = &after.iter().find(|inst| !is_cleanup(inst))?.kind
    else {
        return None;
    };
    let binding = function.locals.get(target.0 as usize)?;
    (matches!(binding.ty, Type::Array { .. })
        && (*initialize || (binding.mutable && !function.parameter_locals.contains(target)))
        && value.source == Source::Value(output)
        && value.mode == UseMode::Consume)
        .then_some(*target)
}

pub(crate) fn owned_aggregate_call_argument(
    program: &Program,
    function: &Function,
    taken: &[(usize, usize)],
    block: &Block,
    producer_position: usize,
    result: &Type,
) -> bool {
    let Some(output) = block
        .instructions
        .get(producer_position)
        .and_then(|inst| inst.output)
    else {
        return false;
    };
    if !owns_string_aggregate(program, result) {
        return false;
    }
    block.instructions[producer_position + 1..]
        .iter()
        .any(|instruction| {
            let InstructionKind::Call { callee, arguments } = &instruction.kind else {
                return false;
            };
            let Some(target) = call_targets(program, function, callee, taken)
                .first()
                .and_then(|target| program.functions.get(*target))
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
                        && parameter.ty == *result
                })
        })
}

/// Recognize exact positional owner destructuring of tuples and consuming
/// `self` struct parameters. Every slot is extracted once, in order, and
/// initialized into a fresh local.
pub(crate) fn tuple_destructure_extractions(
    program: &Program,
    function: &Function,
    block: &Block,
) -> HashMap<usize, (LocalId, LocalId, u32)> {
    let mut recognized = HashMap::new();
    let mut position = 0;
    while position < block.instructions.len() {
        let Some(Instruction {
            kind: InstructionKind::Extract { base, field: 0 },
            ..
        }) = block.instructions.get(position)
        else {
            position += 1;
            continue;
        };
        let Source::Local(source) = base.source else {
            position += 1;
            continue;
        };
        let Some(Type::Struct(type_id)) = function
            .locals
            .get(source.0 as usize)
            .map(|local| &local.ty)
        else {
            position += 1;
            continue;
        };
        let owner_self = function.parameter_locals.contains(&source)
            && function.locals[source.0 as usize].name == "self"
            && function
                .signature
                .parameters
                .first()
                .is_some_and(|parameter| parameter.access == Access::Owned);
        // A heap-owning nominal struct destructured whole (every field in
        // declaration order) moves out like a tuple.
        let nominal_owner = program
            .types
            .get(type_id.0 as usize)
            .is_some_and(|definition| definition.path.module.as_slice() != ["\0tuple"])
            && owns_string_aggregate(program, &Type::Struct(*type_id));
        if !tuple_owns_string(program, type_id.0) && !owner_self && !nominal_owner {
            position += 1;
            continue;
        }
        let Some(TypeDef {
            kind: TypeDefKind::Struct { fields },
            ..
        }) = program.types.get(type_id.0 as usize)
        else {
            position += 1;
            continue;
        };
        let mut bindings = Vec::with_capacity(fields.len());
        let mut cursor = position;
        let mut valid = true;
        for (slot, field_definition) in fields.iter().enumerate() {
            let Some(Instruction {
                kind:
                    InstructionKind::Extract {
                        base: extract_base,
                        field,
                    },
                output: Some(output),
                ..
            }) = block.instructions.get(cursor)
            else {
                valid = false;
                break;
            };
            let expected_mode = if slot + 1 == fields.len() {
                UseMode::Consume
            } else {
                UseMode::Read
            };
            if extract_base.source != Source::Local(source)
                || *field as usize != slot
                || extract_base.mode != expected_mode
                || function.values.get(output.0 as usize) != Some(&field_definition.ty)
            {
                valid = false;
                break;
            }
            let Some(target) = block
                .instructions
                .get(cursor + 1)
                .and_then(|instruction| move_initialization(instruction, Source::Value(*output)))
            else {
                valid = false;
                break;
            };
            if function.parameter_locals.contains(&target)
                || function
                    .locals
                    .get(target.0 as usize)
                    .map(|local| &local.ty)
                    != Some(&field_definition.ty)
            {
                valid = false;
                break;
            }
            bindings.push((cursor, target, *field));
            cursor += 2;
        }
        if valid && !fields.is_empty() {
            for (extract_position, target, field) in bindings {
                recognized.insert(extract_position, (source, target, field));
            }
            position = cursor;
        } else {
            position += 1;
        }
    }
    recognized
}

pub(crate) fn direct_string_tuple_return(
    program: &Program,
    function: &Function,
    block: &Block,
) -> Option<LocalId> {
    if !owns_string_aggregate(program, function.signature.result.as_ref()) {
        return None;
    }
    let TerminatorKind::Return(Some(Operand {
        source: Source::Local(local),
        mode: UseMode::Consume,
        ..
    })) = block.terminator.kind
    else {
        return None;
    };
    Some(local)
}

pub(crate) fn list_share_destination(
    function: &Function,
    reference: &Operand,
    referent: &Type,
) -> Option<LocalId> {
    let Source::Local(local) = reference.source else {
        return None;
    };
    let binding = function.locals.get(local.0 as usize)?;
    (matches!(referent, Type::List(_) | Type::Box(_))
        && reference.mode == UseMode::Share
        && (binding.mutable || function.parameter_locals.contains(&local))
        && matches!(&binding.ty,
            Type::Reference { access: Access::Share, inner } if inner.as_ref() == referent))
    .then_some(local)
}

pub(super) fn struct_binding(function: &Function, instructions: &[Instruction]) -> Option<LocalId> {
    let [constructor, after @ ..] = instructions else {
        return None;
    };
    let output = constructor.output?;
    let InstructionKind::Assign {
        target,
        value,
        initialize: true,
    } = &after.iter().find(|inst| !is_cleanup(inst))?.kind
    else {
        return None;
    };
    (matches!(function.locals.get(target.0 as usize)?.ty, Type::Struct(_))
        && value.source == Source::Value(output)
        && value.mode == UseMode::Consume)
        .then_some(*target)
}

pub(crate) fn struct_move_source(
    function: &Function,
    target: LocalId,
    value: &Operand,
    initialize: bool,
) -> Option<LocalId> {
    let Source::Local(source) = value.source else {
        return None;
    };
    let ty = &function.locals.get(target.0 as usize)?.ty;
    // A new binding, or a whole-owner reassignment of a `var` local: the
    // staged right-hand side moves in and the old value is released once.
    (value.mode == UseMode::Consume
        && matches!(ty, Type::Struct(_) | Type::Enum(_))
        && (initialize || function.locals.get(target.0 as usize)?.mutable)
        && function.locals.get(source.0 as usize)?.ty == *ty
        && (!initialize || !function.parameter_locals.contains(&target)))
    .then_some(source)
}

/// A fixed array that owns String storage may move to another whole array local.
pub(crate) fn array_move_source(
    function: &Function,
    target: LocalId,
    value: &Operand,
    initialize: bool,
) -> Option<LocalId> {
    let Source::Local(source) = value.source else {
        return None;
    };
    let target_binding = function.locals.get(target.0 as usize)?;
    let source_binding = function.locals.get(source.0 as usize)?;
    (matches!(target_binding.ty, Type::Array { .. })
        && target_binding.ty == source_binding.ty
        && value.mode == UseMode::Consume
        && (initialize || target_binding.mutable)
        && (!initialize || !function.parameter_locals.contains(&target)))
    .then_some(source)
}

pub(super) fn is_cleanup(instruction: &Instruction) -> bool {
    instruction.kind.is_cleanup()
}

/// A consumed local transfers its storage to an owned parameter, including
/// List and Box descriptors written through a previous exclusive loan.
pub(super) fn owned_call_transfer(
    program: &Program,
    callee: &Operand,
    position: usize,
    source: &Operand,
) -> Option<(LocalId, usize, LocalId)> {
    let Source::Function(target) = callee.source else {
        return None;
    };
    let target = target.0 as usize;
    let function = program.functions.get(target)?;
    let parameter = function.signature.parameters.get(position)?;
    let Source::Local(local) = source.source else {
        return None;
    };
    if parameter.access != Access::Owned
        || source.mode != UseMode::Consume
        || !owns_string_storage(program, &parameter.ty)
    {
        return None;
    }
    Some((local, target, *function.parameter_locals.get(position)?))
}

/// A heap owner may move to a new local or replace a mutable local.
pub(crate) fn local_move_source(
    function: &Function,
    target: LocalId,
    value: &Operand,
    initialize: bool,
) -> Option<LocalId> {
    let Source::Local(source) = value.source else {
        return None;
    };
    (value.mode == UseMode::Consume
        && (string_destination(function, target, initialize)
            || list_destination(function, target, initialize)))
    .then_some(source)
}

fn list_destination(function: &Function, target: LocalId, initialize: bool) -> bool {
    function.locals.get(target.0 as usize).is_some_and(|local| {
        matches!(local.ty, Type::List(_) | Type::Box(_)) && (initialize || local.mutable)
    }) && (!initialize || !function.parameter_locals.contains(&target))
}

pub(crate) fn string_destination(function: &Function, target: LocalId, initialize: bool) -> bool {
    function
        .locals
        .get(target.0 as usize)
        .is_some_and(|local| local.ty == Type::String && (initialize || local.mutable))
        && (!initialize || !function.parameter_locals.contains(&target))
}
