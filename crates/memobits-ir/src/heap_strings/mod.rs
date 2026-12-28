pub(crate) mod patterns;

use crate::ids::{LocalId, ValueId};
use crate::inst::{Instruction, InstructionKind, TerminatorKind};
use crate::ops::{ArrayInit, Constant, Operand, Source, UseMode};
use crate::owner_model::{owns_list_aggregate, owns_string_aggregate, owns_string_storage};
use crate::program::{Block, Function, Program};
use crate::types::{Access, EntryOutcome, Type, TypeDefKind};
use crate::validate::{is_host_import, is_host_string_input};
use patterns::{
    array_binding, array_move_source, call_binding_result, call_targets, direct_share_owner,
    direct_string_tuple_return, enum_binding, immediate_result_match, is_cleanup,
    local_move_source, owned_call_transfers, return_capture, share_borrows, share_write_root,
    string_share_parameter, struct_binding, struct_move_source, swap_root,
    tuple_destructure_extractions,
};
use std::collections::{BTreeSet, HashMap, HashSet};

#[derive(Default, Clone, PartialEq, Eq)]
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
    // Heap analysis runs before instruction validation. Leave invalid
    // targets and arities to the dedicated closure diagnostics.
    pub(crate) fn declared_parameters(
        &self,
        target: usize,
        captures: usize,
    ) -> Option<&[crate::ParameterType]> {
        let parameters = &self.functions.get(target)?.signature.parameters;
        Some(&parameters[..parameters.len().checked_sub(captures)?])
    }

    /// Heap ownership propagated through bounded local, call and return edges.
    pub fn heap_strings(&self) -> Vec<HeapStrings> {
        HeapStringCollector::new(self).run()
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

struct HeapStringCollector<'a> {
    program: &'a Program,
    taken: Vec<(usize, usize)>,
    facts: Vec<HeapStrings>,
    moves: HashMap<Slot, Vec<Slot>>,
    pending: Vec<Slot>,
}

impl<'a> HeapStringCollector<'a> {
    fn new(program: &'a Program) -> Self {
        Self {
            program,
            taken: program.address_taken(),
            facts: vec![HeapStrings::default(); program.functions.len()],
            moves: HashMap::new(),
            pending: Vec::new(),
        }
    }

    fn run(mut self) -> Vec<HeapStrings> {
        for (index, function) in self.program.functions.iter().enumerate() {
            self.seed_function(index, function);
            let shares = share_borrows(function);
            for block in &function.blocks {
                self.collect_block(index, function, &shares, block);
            }
        }
        self.propagate()
    }

    fn add_move(&mut self, from: Slot, to: Slot) {
        self.moves.entry(from).or_default().push(to);
    }

    fn seed_function(&mut self, index: usize, function: &Function) {
        // A host string input has no body. Its wrapper hands the
        // caller a freshly reserved heap block inside `Some`, so the host
        // import itself is the source of that heap ownership.
        if is_host_string_input(function) {
            self.pending.push(Slot::ResultReturn(index));
            self.pending.push(Slot::Return(index));
        }
        // A binary import has no return instruction to seed the transfer.
        // The bridge copies owned results into the caller's heap, even
        // when the callee returned a literal. Borrowed views stay loans.
        if is_host_import(function)
            && function.path.module[1].starts_with("memobits:package:")
            && function.signature.borrowed_result_source.is_none()
            && owns_string_storage(self.program, &function.signature.result)
        {
            self.pending.push(Slot::Return(index));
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
                    .is_some_and(|local| owns_string_aggregate(self.program, &local.ty))
            {
                self.pending.push(Slot::Local(index, local));
            }
        }
        // A local that holds a List inside an aggregate always owns heap
        // storage, so it is tracked like a heap String owner.
        for (position, local) in function.locals.iter().enumerate() {
            if owns_list_aggregate(self.program, &local.ty) {
                self.pending
                    .push(Slot::Local(index, LocalId(position as u32)));
            }
        }
    }

    fn collect_block(
        &mut self,
        index: usize,
        function: &Function,
        shares: &HashMap<ValueId, Source>,
        block: &Block,
    ) {
        let tuple_extractions = tuple_destructure_extractions(self.program, function, block);
        if let Some((_, source)) = return_capture(block) {
            self.add_move(Slot::Local(index, source), Slot::Return(index));
        } else if let Some(source) = direct_string_tuple_return(self.program, function, block) {
            self.add_move(Slot::Local(index, source), Slot::Return(index));
        }
        for (position, instruction) in block.instructions.iter().enumerate() {
            self.collect_instruction(
                index,
                function,
                shares,
                block,
                position,
                instruction,
                &tuple_extractions,
            );
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn collect_instruction(
        &mut self,
        index: usize,
        function: &Function,
        shares: &HashMap<ValueId, Source>,
        block: &Block,
        position: usize,
        instruction: &Instruction,
        tuple_extractions: &HashMap<usize, (LocalId, LocalId, u32)>,
    ) {
        match &instruction.kind {
            InstructionKind::InitConcatString { target, .. }
            | InstructionKind::InitInterpolatedString { target, .. } => {
                self.pending.push(Slot::Local(index, *target));
            }
            InstructionKind::StructNew { fields, .. } => {
                if let Some(target) = struct_binding(function, &block.instructions[position..]) {
                    for field in fields {
                        if let Source::Local(source) = field.source {
                            self.add_move(Slot::Local(index, source), Slot::Local(index, target));
                        }
                    }
                }
            }
            InstructionKind::ArrayNew {
                init: ArrayInit::Elements(elements),
            } => {
                let destination = array_binding(function, &block.instructions[position..])
                    .map(|target| Slot::Local(index, target))
                    .or_else(|| {
                        let output = instruction.output?;
                        matches!(
                            &block.terminator.kind,
                            TerminatorKind::Return(Some(Operand {
                                source: Source::Value(returned),
                                mode: UseMode::Consume,
                                ..
                            })) if *returned == output
                        )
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
                            self.program,
                            block,
                            operand.source,
                            element,
                            &mut HashSet::new(),
                        ) {
                            self.add_move(Slot::Local(index, source), destination);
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
                                .is_some_and(|ty| owns_string_storage(self.program, ty))
                        {
                            self.pending.push(Slot::Local(index, *target));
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
                        || field_type.is_some_and(|ty| owns_string_aggregate(self.program, ty))
                    {
                        self.add_move(Slot::Local(index, *source), Slot::Local(index, *target));
                    }
                }
            }
            InstructionKind::VariantExtract { base, .. } => {
                if let (Source::Local(source), Some(output)) = (base.source, instruction.output) {
                    let final_extract_consumes_owner = base.mode == UseMode::Consume
                        || block.instructions[position + 1..].iter().any(|later| {
                            matches!(
                                &later.kind,
                                InstructionKind::VariantExtract { base: later_base, .. }
                                    if later_base.source == Source::Local(source)
                                        && later_base.mode == UseMode::Consume
                            )
                        });
                    if final_extract_consumes_owner
                        && function
                            .values
                            .get(output.0 as usize)
                            .is_some_and(|ty| owns_string_storage(self.program, ty))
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
                            self.add_move(Slot::Local(index, source), Slot::Local(index, target));
                        }
                    }
                }
            }
            InstructionKind::Assign {
                target,
                value,
                initialize,
            } => {
                if let Some(source) = local_move_source(function, *target, value, *initialize)
                    .or_else(|| struct_move_source(function, *target, value, *initialize))
                    .or_else(|| array_move_source(function, *target, value, *initialize))
                {
                    self.add_move(Slot::Local(index, source), Slot::Local(index, *target));
                }
            }
            InstructionKind::ValidateUtf8 {
                construct_string: true,
                ..
            }
            | InstructionKind::StringSlice { .. }
            | InstructionKind::EnumNew { .. } => {
                self.collect_enum_or_string_result(index, function, block, position, instruction);
            }
            InstructionKind::ReplaceStringField { target, value, .. } => {
                if let Source::Local(source) = value.source {
                    let parameter = function
                        .parameter_locals
                        .iter()
                        .position(|local| local == target)
                        .filter(|position| {
                            function.signature.parameters[*position].access == Access::Share
                        });
                    let destination = parameter.map_or(Slot::Local(index, *target), |parameter| {
                        Slot::ShareWrite(index, parameter)
                    });
                    self.add_move(Slot::Local(index, source), destination);
                }
            }
            InstructionKind::AppendString { owner, .. } => {
                if let Some((local, shared)) = swap_root(function, owner) {
                    match shared {
                        Some(parameter) => self.pending.push(Slot::ShareWrite(index, parameter)),
                        None => self.pending.push(Slot::Local(index, local)),
                    }
                }
            }
            InstructionKind::SwapPlaces { left, right } => {
                self.collect_swap_places(index, function, left, right);
            }
            InstructionKind::Store { reference, value } => {
                if let (Some(parameter), Source::Local(source)) =
                    (string_share_parameter(function, reference), value.source)
                {
                    self.add_move(
                        Slot::Local(index, source),
                        Slot::ShareWrite(index, parameter),
                    );
                }
            }
            InstructionKind::ClosureNew {
                function: closure,
                captures,
            } => {
                // A closure writes through its capture parameters
                // (the trailing parameters of the lifted function).
                let Some(parameters) = self
                    .program
                    .declared_parameters(closure.0 as usize, captures.len())
                else {
                    return;
                };
                let declared = parameters.len();
                for (offset, capture) in captures.iter().enumerate() {
                    if let Some((owner, parameter)) = direct_share_owner(function, shares, capture)
                    {
                        self.add_move(
                            Slot::ShareWrite(closure.0 as usize, declared + offset),
                            parameter
                                .map_or(Slot::Local(index, owner), |p| Slot::ShareWrite(index, p)),
                        );
                    }
                }
            }
            InstructionKind::Call { callee, arguments } => {
                self.collect_call(index, function, block, position, callee, arguments);
            }
            _ => {}
        }
    }

    fn collect_enum_or_string_result(
        &mut self,
        index: usize,
        function: &Function,
        block: &Block,
        position: usize,
        instruction: &Instruction,
    ) {
        if matches!(instruction.kind, InstructionKind::EnumNew { .. }) {
            let enum_destination = enum_binding(function, &block.instructions[position..])
                .map(|target| Slot::Local(index, target))
                .or_else(|| {
                    let output = instruction.output?;
                    matches!(
                        block.terminator.kind,
                        TerminatorKind::Return(Some(Operand {
                            source: Source::Value(value),
                            mode: UseMode::Consume,
                            ..
                        })) if value == output
                    )
                    .then_some(Slot::Return(index))
                });
            if let Some(destination) = enum_destination {
                if let InstructionKind::EnumNew { payload, .. } = &instruction.kind {
                    for operand in payload {
                        match operand.source {
                            Source::Local(source) => {
                                self.add_move(Slot::Local(index, source), destination);
                            }
                            Source::Value(value) => {
                                let producer = block.instructions[..position]
                                    .iter()
                                    .find(|candidate| candidate.output == Some(value));
                                match producer.map(|candidate| &candidate.kind) {
                                    Some(InstructionKind::Capture(Operand {
                                        source: Source::Local(source),
                                        mode: UseMode::Consume,
                                        ..
                                    })) => {
                                        self.add_move(Slot::Local(index, *source), destination);
                                    }
                                    Some(InstructionKind::Call { callee, .. }) => {
                                        for callee in call_targets(
                                            self.program,
                                            function,
                                            callee,
                                            &self.taken,
                                        ) {
                                            self.add_move(Slot::Return(callee), destination);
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
            InstructionKind::ValidateUtf8 { .. } | InstructionKind::StringSlice { .. } => {
                (instruction.output, None)
            }
            _ => match owned_ok(self.program, function, instruction) {
                Some((value, source)) => (Some(value), Some(source)),
                None => (None, None),
            },
        };
        if let Some(value) = value {
            let destination = if matches!(instruction.kind, InstructionKind::StringSlice { .. }) {
                if returns_ok(block, position, value) {
                    Some(Slot::Return(index))
                } else {
                    enum_binding(function, &block.instructions[position..])
                        .map(|target| Slot::Local(index, target))
                }
            } else if returns_ok(block, position, value) {
                Some(Slot::ResultReturn(index))
            } else {
                immediate_result_match(self.program, function, block, position)
                    .map(|target| Slot::Local(index, target))
            };
            if let Some(destination) = destination {
                self.facts[index].approved_ok.insert(value);
                if let Some(source) = source {
                    self.add_move(Slot::Local(index, source), destination);
                } else {
                    self.pending.push(destination);
                }
            }
        }
    }

    fn collect_swap_places(
        &mut self,
        index: usize,
        function: &Function,
        left: &Operand,
        right: &Operand,
    ) {
        // A swap transfers the addressed values, not their containing owners.
        // In particular, swapping scalar elements of a shared List must not
        // mark unrelated locals as String owners.
        let referent = match left.source {
            Source::Local(local) => function.locals.get(local.0 as usize).map(|local| &local.ty),
            Source::Value(value) => function.values.get(value.0 as usize),
            Source::Function(_) => None,
        };
        if !referent.is_some_and(|ty| match ty {
            Type::Reference { inner, .. } => owns_string_storage(self.program, inner),
            _ => false,
        }) {
            return;
        }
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
            self.add_move(left_slot, right_slot);
            self.add_move(right_slot, left_slot);
            // The contents of a shared parameter are unknown here.
            if left_shared && !right_shared {
                self.pending.push(Slot::Local(index, right_local));
            }
            if right_shared && !left_shared {
                self.pending.push(Slot::Local(index, left_local));
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn collect_call(
        &mut self,
        index: usize,
        function: &Function,
        block: &Block,
        position: usize,
        callee: &Operand,
        arguments: &[Operand],
    ) {
        let targets = call_targets(self.program, function, callee, &self.taken);
        for (arg_pos, argument) in arguments.iter().enumerate() {
            for (source, target, parameter) in
                owned_call_transfers(self.program, &targets, callee, arg_pos, argument)
            {
                self.add_move(Slot::Local(index, source), Slot::Local(target, parameter));
            }
            if let Some((owner, parameter)) = share_write_root(function, argument) {
                let destination = parameter.map_or(Slot::Local(index, owner), |parameter| {
                    Slot::ShareWrite(index, parameter)
                });
                for &callee_id in &targets {
                    self.add_move(Slot::ShareWrite(callee_id, arg_pos), destination);
                }
            }
        }
        if let Source::Function(callee) = callee.source {
            if let Some(target) = immediate_result_match(self.program, function, block, position) {
                self.add_move(
                    Slot::ResultReturn(callee.0 as usize),
                    Slot::Local(index, target),
                );
            }
        }
        if let Some((_, target)) = call_binding_result(
            self.program,
            function,
            callee,
            &block.instructions[position..],
        ) {
            for callee_id in targets {
                self.add_move(Slot::Return(callee_id), Slot::Local(index, target));
            }
        }
    }

    fn propagate(mut self) -> Vec<HeapStrings> {
        while let Some(source) = self.pending.pop() {
            let changed = match source {
                Slot::Local(function, local) => self.facts[function].locals.insert(local),
                Slot::ShareWrite(function, parameter) => {
                    self.facts[function].writes_heap.insert(parameter)
                }
                Slot::ResultReturn(function) => {
                    !std::mem::replace(&mut self.facts[function].returns_heap_ok, true)
                }
                Slot::Return(function) => {
                    !std::mem::replace(&mut self.facts[function].returns_heap, true)
                }
            };
            if changed {
                if let Some(targets) = self.moves.get(&source) {
                    self.pending.extend(targets);
                }
            }
        }
        self.facts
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
