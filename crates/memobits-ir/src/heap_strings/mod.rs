pub(crate) mod patterns;

use crate::ids::{LocalId, ValueId};
use crate::inst::{Instruction, InstructionKind, TerminatorKind};
use crate::ops::{ArrayInit, Constant, Operand, Source, UseMode};
use crate::owner_model::{owns_list_aggregate, owns_string_aggregate, owns_string_storage};
use crate::program::{Block, Function, Program};
use crate::types::{Access, EntryOutcome, Type, TypeDefKind};
use crate::validate::is_console_read_line;
use patterns::{
    array_binding, array_move_source, call_binding_result, call_targets, direct_share_owner,
    direct_string_tuple_return, enum_binding, immediate_result_match, is_cleanup,
    local_move_source, owned_call_transfers, return_capture, share_borrows, string_share_parameter,
    struct_binding, struct_move_source, swap_root, tuple_destructure_extractions,
};
use std::collections::{BTreeSet, HashMap, HashSet};

#[derive(Default, Clone)]
pub struct HeapStrings {
    pub locals: HashSet<LocalId>,
    pub(crate) returns_heap: bool,
    pub returns_heap_ok: bool,
    pub(crate) writes_heap: HashSet<usize>,
    pub(crate) approved_ok: HashSet<ValueId>,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Slot {
    Local(usize, LocalId),
    Return(usize),
    ResultReturn(usize),
    ShareWrite(usize, usize),
}

impl Program {
    /// Heap ownership propagated through bounded local, call and return edges.
    pub fn heap_strings(&self) -> Vec<HeapStrings> {
        let mut facts = vec![HeapStrings::default(); self.functions.len()];
        let taken = self.address_taken();
        let mut moves: HashMap<Slot, Vec<Slot>> = HashMap::new();
        let mut pending = Vec::new();
        for (index, function) in self.functions.iter().enumerate() {
            // `memobits:console.read_line` has no body: its wrapper hands the
            // caller a freshly reserved heap block inside `Some`, so the host
            // import itself is the source of that heap ownership.
            if is_console_read_line(function) {
                pending.push(Slot::ResultReturn(index));
                pending.push(Slot::Return(index));
            }
            for (position, local) in function.parameter_locals.iter().copied().enumerate() {
                if function
                    .signature
                    .parameters
                    .get(position)
                    .is_some_and(|parameter| parameter.access == Access::Owned)
                    && function
                        .locals
                        .get(local.0 as usize)
                        .is_some_and(|local| owns_string_aggregate(self, &local.ty))
                {
                    pending.push(Slot::Local(index, local));
                }
            }
            // A local that holds a List inside an aggregate always owns heap
            // storage, so it is tracked like a heap String owner.
            for (position, local) in function.locals.iter().enumerate() {
                if owns_list_aggregate(self, &local.ty) {
                    pending.push(Slot::Local(index, LocalId(position as u32)));
                }
            }
            let shares = share_borrows(function);
            for block in &function.blocks {
                let tuple_extractions = tuple_destructure_extractions(self, function, block);
                if let Some((_, source)) = return_capture(block) {
                    moves
                        .entry(Slot::Local(index, source))
                        .or_default()
                        .push(Slot::Return(index));
                } else if let Some(source) = direct_string_tuple_return(self, function, block) {
                    moves
                        .entry(Slot::Local(index, source))
                        .or_default()
                        .push(Slot::Return(index));
                }
                for (position, instruction) in block.instructions.iter().enumerate() {
                    match &instruction.kind {
                        InstructionKind::InitConcatString { target, .. }
                        | InstructionKind::InitInterpolatedString { target, .. } => {
                            pending.push(Slot::Local(index, *target));
                        }
                        InstructionKind::StructNew { fields, .. } => {
                            if let Some(target) =
                                struct_binding(function, &block.instructions[position..])
                            {
                                for field in fields {
                                    if let Source::Local(source) = field.source {
                                        moves
                                            .entry(Slot::Local(index, source))
                                            .or_default()
                                            .push(Slot::Local(index, target));
                                    }
                                }
                            }
                        }
                        InstructionKind::ArrayNew {
                            init: ArrayInit::Elements(elements),
                        } => {
                            let destination =
                                array_binding(function, &block.instructions[position..])
                                    .map(|target| Slot::Local(index, target))
                                    .or_else(|| {
                                        let output = instruction.output?;
                                        matches!(&block.terminator.kind,
                                    TerminatorKind::Return(Some(Operand {
                                        source: Source::Value(returned),
                                        mode: UseMode::Consume,
                                        ..
                                    })) if *returned == output)
                                        .then_some(Slot::Return(index))
                                    });
                            if let (Some(destination), Some(Type::Array { element, .. })) = (
                                destination,
                                instruction
                                    .output
                                    .and_then(|output| function.values.get(output.0 as usize)),
                            ) {
                                for operand in elements {
                                    for source in owned_storage_sources(
                                        self,
                                        block,
                                        operand.source,
                                        element,
                                        &mut HashSet::new(),
                                    ) {
                                        moves
                                            .entry(Slot::Local(index, source))
                                            .or_default()
                                            .push(destination);
                                    }
                                }
                            }
                        }
                        InstructionKind::ListPop { .. } | InstructionKind::ListRemove { .. } => {
                            // A popped or removed owner moves into the binding that takes it.
                            if let (Some(output), Some(next)) = (
                                instruction.output,
                                block.instructions[position + 1..]
                                    .iter()
                                    .find(|inst| !is_cleanup(inst)),
                            ) {
                                if let InstructionKind::Assign {
                                    target,
                                    value,
                                    initialize: true,
                                } = &next.kind
                                {
                                    if value.source == Source::Value(output)
                                        && value.mode == UseMode::Consume
                                        && function
                                            .values
                                            .get(output.0 as usize)
                                            .is_some_and(|ty| owns_string_storage(self, ty))
                                    {
                                        pending.push(Slot::Local(index, *target));
                                    }
                                }
                            }
                        }
                        InstructionKind::Extract { .. } => {
                            if let Some((source, target, _)) = tuple_extractions.get(&position) {
                                let field_type = instruction
                                    .output
                                    .and_then(|value| function.values.get(value.0 as usize));
                                if field_type == Some(&Type::String)
                                    || field_type.is_some_and(|ty| owns_string_aggregate(self, ty))
                                {
                                    moves
                                        .entry(Slot::Local(index, *source))
                                        .or_default()
                                        .push(Slot::Local(index, *target));
                                }
                            }
                        }
                        InstructionKind::VariantExtract { base, .. } => {
                            if let (Source::Local(source), Some(output)) =
                                (base.source, instruction.output)
                            {
                                let final_extract_consumes_owner = base.mode == UseMode::Consume
                                    || block.instructions[position + 1..].iter().any(|later| {
                                        matches!(&later.kind,
                                            InstructionKind::VariantExtract { base: later_base, .. }
                                                if later_base.source == Source::Local(source)
                                                    && later_base.mode == UseMode::Consume)
                                    });
                                if final_extract_consumes_owner
                                    && function
                                        .values
                                        .get(output.0 as usize)
                                        .is_some_and(|ty| owns_string_storage(self, ty))
                                {
                                    let target = block.instructions[position + 1..]
                                        .iter()
                                        .find(|inst| !is_cleanup(inst))
                                        .and_then(|inst| match &inst.kind {
                                            InstructionKind::Assign {
                                                target,
                                                value,
                                                initialize: true,
                                            } if value.source == Source::Value(output)
                                                && value.mode == UseMode::Consume =>
                                            {
                                                Some(*target)
                                            }
                                            _ => None,
                                        });
                                    if let Some(target) = target {
                                        moves
                                            .entry(Slot::Local(index, source))
                                            .or_default()
                                            .push(Slot::Local(index, target));
                                    }
                                }
                            }
                        }
                        InstructionKind::Assign {
                            target,
                            value,
                            initialize,
                        } => {
                            if let Some(source) =
                                local_move_source(function, *target, value, *initialize)
                                    .or_else(|| {
                                        struct_move_source(function, *target, value, *initialize)
                                    })
                                    .or_else(|| {
                                        array_move_source(function, *target, value, *initialize)
                                    })
                            {
                                moves
                                    .entry(Slot::Local(index, source))
                                    .or_default()
                                    .push(Slot::Local(index, *target));
                            }
                        }
                        InstructionKind::ValidateUtf8 {
                            construct_string: true,
                            ..
                        }
                        | InstructionKind::StringSlice { .. }
                        | InstructionKind::EnumNew { .. } => {
                            if matches!(instruction.kind, InstructionKind::EnumNew { .. }) {
                                let enum_destination =
                                    enum_binding(function, &block.instructions[position..])
                                        .map(|target| Slot::Local(index, target))
                                        .or_else(|| {
                                            let output = instruction.output?;
                                            matches!(block.terminator.kind,
                                        TerminatorKind::Return(Some(Operand {
                                            source: Source::Value(value),
                                            mode: UseMode::Consume,
                                            ..
                                        })) if value == output)
                                            .then_some(Slot::Return(index))
                                        });
                                if let Some(destination) = enum_destination {
                                    if let InstructionKind::EnumNew { payload, .. } =
                                        &instruction.kind
                                    {
                                        for operand in payload {
                                            match operand.source {
                                                Source::Local(source) => {
                                                    moves
                                                        .entry(Slot::Local(index, source))
                                                        .or_default()
                                                        .push(destination);
                                                }
                                                Source::Value(value) => {
                                                    let producer = block.instructions[..position]
                                                        .iter()
                                                        .find(|candidate| {
                                                            candidate.output == Some(value)
                                                        });
                                                    match producer.map(|candidate| &candidate.kind)
                                                    {
                                                        Some(InstructionKind::Capture(
                                                            Operand {
                                                                source: Source::Local(source),
                                                                mode: UseMode::Consume,
                                                                ..
                                                            },
                                                        )) => {
                                                            moves
                                                                .entry(Slot::Local(index, *source))
                                                                .or_default()
                                                                .push(destination);
                                                        }
                                                        Some(InstructionKind::Call {
                                                            callee,
                                                            ..
                                                        }) => {
                                                            for callee in call_targets(
                                                                self, function, callee, &taken,
                                                            ) {
                                                                moves
                                                                    .entry(Slot::Return(callee))
                                                                    .or_default()
                                                                    .push(destination);
                                                            }
                                                        }
                                                        _ => {}
                                                    }
                                                }
                                                Source::Function(_) => {}
                                            }
                                        }
                                    }
                                }
                            }
                            let (value, source) = match instruction.kind {
                                InstructionKind::ValidateUtf8 { .. }
                                | InstructionKind::StringSlice { .. } => (instruction.output, None),
                                _ => match owned_ok(self, function, instruction) {
                                    Some((value, source)) => (Some(value), Some(source)),
                                    None => (None, None),
                                },
                            };
                            if let Some(value) = value {
                                let destination = if matches!(
                                    instruction.kind,
                                    InstructionKind::StringSlice { .. }
                                ) {
                                    if returns_ok(block, position, value) {
                                        Some(Slot::Return(index))
                                    } else {
                                        enum_binding(function, &block.instructions[position..])
                                            .map(|target| Slot::Local(index, target))
                                    }
                                } else if returns_ok(block, position, value) {
                                    Some(Slot::ResultReturn(index))
                                } else {
                                    immediate_result_match(self, function, block, position)
                                        .map(|target| Slot::Local(index, target))
                                };
                                if let Some(destination) = destination {
                                    facts[index].approved_ok.insert(value);
                                    if let Some(source) = source {
                                        moves
                                            .entry(Slot::Local(index, source))
                                            .or_default()
                                            .push(destination);
                                    } else {
                                        pending.push(destination);
                                    }
                                }
                            }
                        }
                        InstructionKind::ReplaceStringField { target, value, .. } => {
                            if let Source::Local(source) = value.source {
                                let parameter = function
                                    .parameter_locals
                                    .iter()
                                    .position(|local| local == target)
                                    .filter(|position| {
                                        function.signature.parameters[*position].access
                                            == Access::Share
                                    });
                                let destination = parameter
                                    .map_or(Slot::Local(index, *target), |parameter| {
                                        Slot::ShareWrite(index, parameter)
                                    });
                                moves
                                    .entry(Slot::Local(index, source))
                                    .or_default()
                                    .push(destination);
                            }
                        }
                        InstructionKind::AppendString { owner, .. } => {
                            if let Some((local, shared)) = swap_root(function, owner) {
                                match shared {
                                    Some(parameter) => {
                                        pending.push(Slot::ShareWrite(index, parameter))
                                    }
                                    None => pending.push(Slot::Local(index, local)),
                                }
                            }
                        }
                        InstructionKind::SwapPlaces { left, right } => {
                            let slots = [left, right].map(|reference| {
                                swap_root(function, reference).map(|(local, shared)| {
                                    (
                                        local,
                                        match shared {
                                            Some(parameter) => Slot::ShareWrite(index, parameter),
                                            None => Slot::Local(index, local),
                                        },
                                        shared.is_some(),
                                    )
                                })
                            });
                            if let [Some((left_local, left_slot, left_shared)), Some((right_local, right_slot, right_shared))] =
                                slots
                            {
                                moves.entry(left_slot).or_default().push(right_slot);
                                moves.entry(right_slot).or_default().push(left_slot);
                                // The contents of a shared parameter are unknown here.
                                if left_shared && !right_shared {
                                    pending.push(Slot::Local(index, right_local));
                                }
                                if right_shared && !left_shared {
                                    pending.push(Slot::Local(index, left_local));
                                }
                            }
                        }
                        InstructionKind::Store { reference, value } => {
                            if let (Some(parameter), Source::Local(source)) =
                                (string_share_parameter(function, reference), value.source)
                            {
                                moves
                                    .entry(Slot::Local(index, source))
                                    .or_default()
                                    .push(Slot::ShareWrite(index, parameter));
                            }
                        }
                        InstructionKind::ClosureNew {
                            function: closure,
                            captures,
                        } => {
                            // A closure writes through its capture parameters
                            // (the trailing parameters of the lifted function).
                            let declared = self.functions[closure.0 as usize]
                                .signature
                                .parameters
                                .len()
                                - captures.len();
                            for (offset, capture) in captures.iter().enumerate() {
                                if let Some(owner) = direct_share_owner(function, &shares, capture)
                                {
                                    moves
                                        .entry(Slot::ShareWrite(
                                            closure.0 as usize,
                                            declared + offset,
                                        ))
                                        .or_default()
                                        .push(Slot::Local(index, owner));
                                }
                            }
                        }
                        InstructionKind::Call { callee, arguments } => {
                            let targets = call_targets(self, function, callee, &taken);
                            for (position, argument) in arguments.iter().enumerate() {
                                for (source, target, parameter) in
                                    owned_call_transfers(self, &targets, callee, position, argument)
                                {
                                    moves
                                        .entry(Slot::Local(index, source))
                                        .or_default()
                                        .push(Slot::Local(target, parameter));
                                }
                                if let Some(owner) = direct_share_owner(function, &shares, argument)
                                {
                                    for callee in &targets {
                                        moves
                                            .entry(Slot::ShareWrite(*callee, position))
                                            .or_default()
                                            .push(Slot::Local(index, owner));
                                    }
                                }
                            }
                            if let Source::Function(callee) = callee.source {
                                if let Some(target) =
                                    immediate_result_match(self, function, block, position)
                                {
                                    moves
                                        .entry(Slot::ResultReturn(callee.0 as usize))
                                        .or_default()
                                        .push(Slot::Local(index, target));
                                }
                            }
                            if let Some(result) = call_binding_result(
                                self,
                                function,
                                callee,
                                &block.instructions[position..],
                            ) {
                                let (_, target) = result;
                                for callee in &targets {
                                    moves
                                        .entry(Slot::Return(*callee))
                                        .or_default()
                                        .push(Slot::Local(index, target));
                                }
                            }
                        }
                        _ => {}
                    }
                }
            }
        }
        while let Some(source) = pending.pop() {
            let changed = match source {
                Slot::Local(function, local) => facts[function].locals.insert(local),
                Slot::ShareWrite(function, parameter) => {
                    facts[function].writes_heap.insert(parameter)
                }
                Slot::ResultReturn(function) => {
                    !std::mem::replace(&mut facts[function].returns_heap_ok, true)
                }
                Slot::Return(function) => {
                    !std::mem::replace(&mut facts[function].returns_heap, true)
                }
            };
            if changed {
                if let Some(targets) = moves.get(&source) {
                    pending.extend(targets);
                }
            }
        }
        facts
    }

    /// Functions whose value is taken (`Constant::Function`, or a closure
    /// created by `ClosureNew`) anywhere, with the number of trailing capture
    /// parameters of each (0 for a plain function).
    pub(crate) fn address_taken(&self) -> Vec<(usize, usize)> {
        let mut taken = BTreeSet::new();
        for function in &self.functions {
            for block in &function.blocks {
                for instruction in &block.instructions {
                    match &instruction.kind {
                        InstructionKind::Constant(Constant::Function(target)) => {
                            taken.insert((target.0 as usize, 0));
                        }
                        InstructionKind::ClosureOwned {
                            function: target,
                            enum_ty,
                            variant,
                            ..
                        } => {
                            let captures = match self.types.get(enum_ty.0 as usize).map(|t| &t.kind)
                            {
                                Some(TypeDefKind::Enum { variants }) => variants
                                    .get(*variant as usize)
                                    .map_or(0, |variant| variant.payload.len()),
                                _ => 0,
                            };
                            taken.insert((target.0 as usize, captures));
                        }
                        InstructionKind::ClosureNew {
                            function: target,
                            captures,
                        } => {
                            taken.insert((target.0 as usize, captures.len()));
                        }
                        _ => {}
                    }
                }
            }
        }
        taken.into_iter().collect()
    }
}

fn owned_storage_sources(
    program: &Program,
    block: &Block,
    source: Source,
    ty: &Type,
    visited: &mut HashSet<ValueId>,
) -> Vec<LocalId> {
    if !owns_string_storage(program, ty) {
        return Vec::new();
    }
    let Source::Value(value) = source else {
        return match source {
            Source::Local(local) => vec![local],
            _ => Vec::new(),
        };
    };
    if !visited.insert(value) {
        return Vec::new();
    }
    let Some(producer) = block
        .instructions
        .iter()
        .find(|instruction| instruction.output == Some(value))
    else {
        visited.remove(&value);
        return Vec::new();
    };
    let mut sources = Vec::new();
    match &producer.kind {
        InstructionKind::Capture(operand) => {
            sources.extend(owned_storage_sources(
                program,
                block,
                operand.source,
                ty,
                visited,
            ));
        }
        InstructionKind::StructNew { ty: id, fields } => {
            if let Some(definition) = program.types.get(id.0 as usize) {
                if let TypeDefKind::Struct { fields: declared } = &definition.kind {
                    for (operand, field) in fields.iter().zip(declared) {
                        sources.extend(owned_storage_sources(
                            program,
                            block,
                            operand.source,
                            &field.ty,
                            visited,
                        ));
                    }
                }
            }
        }
        InstructionKind::ArrayNew {
            init: ArrayInit::Elements(elements),
        } => {
            if let Type::Array { element, .. } = ty {
                for operand in elements {
                    sources.extend(owned_storage_sources(
                        program,
                        block,
                        operand.source,
                        element,
                        visited,
                    ));
                }
            }
        }
        InstructionKind::EnumNew {
            ty: id,
            variant,
            payload,
        } => {
            if let Some(definition) = program.types.get(id.0 as usize) {
                if let TypeDefKind::Enum { variants } = &definition.kind {
                    if let Some(declared) = variants.get(*variant as usize) {
                        for (operand, field) in payload.iter().zip(&declared.payload) {
                            sources.extend(owned_storage_sources(
                                program,
                                block,
                                operand.source,
                                field,
                                visited,
                            ));
                        }
                    }
                }
            }
        }
        _ => {}
    }
    visited.remove(&value);
    sources
}

fn owned_ok(
    program: &Program,
    function: &Function,
    pack: &Instruction,
) -> Option<(ValueId, LocalId)> {
    let InstructionKind::EnumNew {
        ty,
        variant: 0,
        payload,
    } = &pack.kind
    else {
        return None;
    };
    if program.types.get(ty.0 as usize)?.entry_outcome != Some(EntryOutcome::Result) {
        return None;
    }
    let [Operand {
        source: Source::Local(source),
        mode: UseMode::Consume,
        ..
    }] = payload.as_slice()
    else {
        return None;
    };
    (function.locals.get(source.0 as usize)?.ty == Type::String).then_some((pack.output?, *source))
}

fn returns_ok(block: &Block, position: usize, result: ValueId) -> bool {
    block.instructions[position + 1..].iter().all(is_cleanup)
        && matches!(block.terminator.kind, TerminatorKind::Return(Some(Operand {
            source: Source::Value(value), mode: UseMode::Consume, ..
        })) if value == result)
}

fn move_initialization(instruction: &Instruction, source: Source) -> Option<LocalId> {
    match &instruction.kind {
        InstructionKind::Assign {
            target,
            value,
            initialize: true,
        } if value.source == source && value.mode == UseMode::Consume => Some(*target),
        _ => None,
    }
}
