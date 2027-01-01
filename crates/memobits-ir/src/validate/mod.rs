pub mod cfg;
mod escapes;
pub mod inst;
mod scoped_string;
pub mod types;

use crate::ids::{BlockId, FunctionId, ValueId, HOST_IMPORT_MODULE};
use crate::inst::InstructionKind;
use crate::ops::{Operand, Source, UseMode};
use crate::program::{Function, Program, ValidationError};
use crate::types::Type;
use cfg::validate_terminator;
use escapes::validate_operand_escapes;
use inst::{validate_extract_consumption, validate_instruction};
use std::collections::HashSet;
use types::{
    parameter_local_type, validate_parameter_type, validate_signature_value_type,
    validate_type_shape,
};

impl Program {
    /// Check shape, indices, edge arguments, and basic operand types. This is
    /// not a complete type, dominance, or ownership proof.
    pub fn validate(&self) -> Result<(), Vec<ValidationError>> {
        memobits_diagnostics::compiler_phase!(Verify);
        self.validate_functions(&self.heap_strings(), &self.address_taken(), &[])
    }

    pub(crate) fn validate_functions(
        &self,
        heap_strings: &[crate::HeapStrings],
        taken: &[(usize, usize)],
        reused: &[bool],
    ) -> Result<(), Vec<ValidationError>> {
        let mut errors = Vec::new();
        self.validate_types(&mut errors);
        let count = self.functions.len();
        let mut paths = HashSet::with_capacity(count);
        let mut unique = self.functions.iter().map(|f| paths.insert(&f.path));
        // Duplicate paths are program-wide. Decide them before partitioning,
        // then emit errors at the original position even for reused rows.
        static ACTIVE: std::sync::Mutex<()> = std::sync::Mutex::new(());
        let permit = (count >= 512
            && self
                .functions
                .iter()
                .enumerate()
                .filter(|(i, f)| {
                    reused.get(*i) != Some(&true)
                        && f.values.len() + f.locals.len() + f.blocks.len() >= 5
                })
                .take(128)
                .count()
                == 128
            && std::thread::available_parallelism().is_ok_and(|n| n.get() > 1))
        .then(|| ACTIVE.try_lock().ok())
        .flatten();
        if let Some(_guard) = permit {
            let unique = unique.collect::<Vec<_>>();
            let mid = count / 2;
            let batch = |start, flags: &[bool]| {
                self.validate_batch(
                    heap_strings,
                    taken,
                    reused,
                    start,
                    &mut flags.iter().copied(),
                )
            };
            std::thread::scope(|scope| {
                let second = || batch(mid, &unique[mid..]);
                let worker = std::thread::Builder::new().spawn_scoped(scope, second);
                errors.extend(batch(0, &unique[..mid]));
                errors.extend(match worker {
                    Ok(handle) => handle
                        .join()
                        .unwrap_or_else(|panic| std::panic::resume_unwind(panic)),
                    Err(_) => second(),
                });
            });
        } else {
            errors.extend(self.validate_batch(heap_strings, taken, reused, 0, &mut unique));
        }
        if errors.is_empty() {
            Ok(())
        } else {
            Err(errors)
        }
    }

    fn validate_batch(
        &self,
        heap_strings: &[crate::HeapStrings],
        taken: &[(usize, usize)],
        reused: &[bool],
        start: usize,
        unique: &mut dyn Iterator<Item = bool>,
    ) -> Vec<ValidationError> {
        let mut errors = Vec::new();
        let type_count = self.types.len();
        // Each validation worker owns its scratch space. Clear even when
        // consecutive functions have the same value count and reuse IDs.
        let mut defined = Vec::new();
        let mut read_only = Vec::new();
        for (offset, is_unique) in unique.enumerate() {
            let index = start + offset;
            let function = &self.functions[index];
            let id = FunctionId(index as u32);
            if function.span.start > function.span.end {
                push(&mut errors, id, None, "reversed function span");
            }
            if !is_unique {
                push(&mut errors, id, None, "duplicate canonical function path");
            }
            if reused.get(index) == Some(&true) {
                continue;
            }
            if function.path.package.is_empty()
                || function.path.name.is_empty()
                || function.path.module.is_empty()
                || function.path.module.iter().any(String::is_empty)
            {
                push(&mut errors, id, None, "invalid canonical function path");
            }
            if function.blocks.get(function.entry.0 as usize).is_none() {
                push(&mut errors, id, None, "entry block does not exist");
            } else if !function.blocks[function.entry.0 as usize]
                .parameters
                .is_empty()
            {
                push(
                    &mut errors,
                    id,
                    Some(function.entry),
                    "entry block cannot have parameters",
                );
            }
            if let Some(source) = function.signature.borrowed_result_source {
                let source_is_borrowed_string = function
                    .signature
                    .parameters
                    .get(source)
                    .is_some_and(|parameter| {
                        matches!(
                            parameter.access,
                            crate::types::Access::Borrow | crate::types::Access::Share
                        ) && parameter.ty == Type::String
                    });
                if !source_is_borrowed_string
                    || self.borrowed_string_option_count(&function.signature.result) == 0
                {
                    push(
                        &mut errors,
                        id,
                        None,
                        "borrowed result source must name a borrowed String parameter of a borrow Option result",
                    );
                }
            } else if self.is_borrow_string_option(&function.signature.result) {
                push(
                    &mut errors,
                    id,
                    None,
                    "borrow Option function results require a declared borrowed result source",
                );
            }
            if self.signature_contains_borrow_option(&function.signature) {
                push(
                    &mut errors,
                    id,
                    None,
                    "borrow Option is not supported in signatures except for a declared borrowed String result",
                );
            }
            for ty in function
                .locals
                .iter()
                .map(|local| &local.ty)
                .chain(&function.values)
            {
                let borrowed_string_option = self.is_borrow_string_option(ty)
                    || matches!(ty, Type::Reference { inner, .. } if self.is_borrow_string_option(inner));
                if self.contains_borrow_option(ty)
                    && !self.is_borrow_option(ty)
                    && !borrowed_string_option
                    && (self.borrowed_string_option_count(ty) == 0
                        || matches!(ty, Type::Reference { .. }))
                {
                    push(
                        &mut errors,
                        id,
                        None,
                        "borrow Option cannot be nested or addressed",
                    );
                }
            }
            for parameter in &function.signature.parameters {
                validate_parameter_type(
                    type_count,
                    &parameter.ty,
                    &mut errors,
                    id,
                    "function parameter",
                );
            }
            validate_signature_value_type(
                type_count,
                &function.signature.result,
                &mut errors,
                id,
                "function result",
            );
            for local in &function.locals {
                if local.span.start > local.span.end {
                    push(&mut errors, id, None, "reversed local span");
                }
                validate_type_shape(type_count, &local.ty, &mut errors, id, "local");
            }
            for value in &function.values {
                validate_type_shape(type_count, value, &mut errors, id, "value");
            }
            if function.parameter_locals.len() != function.signature.parameters.len() {
                push(
                    &mut errors,
                    id,
                    None,
                    "parameter local count differs from signature",
                );
            }
            let mut parameter_set = HashSet::new();
            for (local, parameter) in function
                .parameter_locals
                .iter()
                .zip(&function.signature.parameters)
            {
                if !parameter_set.insert(*local) {
                    push(
                        &mut errors,
                        id,
                        None,
                        "parameter local is listed more than once",
                    );
                }
                match function.locals.get(local.0 as usize) {
                    None => push(&mut errors, id, None, "parameter local is out of range"),
                    Some(slot) if slot.ty != parameter_local_type(parameter) => push(
                        &mut errors,
                        id,
                        None,
                        "parameter local type differs from signature access mode",
                    ),
                    _ => {}
                }
            }
            // Valid IDs form a dense range. Size both rows from the validated
            // table extent, never from the ID supplied by an instruction.
            defined.clear();
            defined.resize(function.values.len(), false);
            read_only.clear();
            read_only.resize(function.values.len(), false);
            let mut loans = HashSet::new();
            let mut borrow_option_initializers = HashSet::new();
            for (block_index, block) in function.blocks.iter().enumerate() {
                let block_id = BlockId(block_index as u32);
                let reversed = |span: memobits_diagnostics::Span| span.start > span.end;
                let mut invalid_span = block.terminator.span.is_some_and(reversed);
                block
                    .terminator
                    .kind
                    .for_each_operand(|operand| invalid_span |= operand.span.is_some_and(reversed));
                for value in &block.parameters {
                    if matches!(
                        function.values.get(value.0 as usize),
                        Some(Type::List(_) | Type::Box(_))
                    ) {
                        push(
                            &mut errors,
                            id,
                            Some(block_id),
                            "List cannot be passed across a block edge",
                        );
                    }
                    define_value(*value, &mut defined, &mut errors, id, block_id);
                }
                for (instruction_index, instruction) in block.instructions.iter().enumerate() {
                    invalid_span |= instruction.span.is_some_and(reversed);
                    instruction.kind.for_each_operand(|operand| {
                        invalid_span |= operand.span.is_some_and(reversed)
                    });
                    validate_instruction(self, function, instruction, &mut errors, id, block_id);
                    if matches!(
                        instruction.kind,
                        InstructionKind::ElementAddr {
                            bounds_proven: true,
                            ..
                        }
                    ) && !function.fixed_index_in_bounds(block, instruction_index)
                    {
                        push(
                            &mut errors,
                            id,
                            Some(block_id),
                            "invalid fixed array bounds proof",
                        );
                    }
                    // Initialization is a declaration site. A loop may execute
                    // that site again, but a second site would permit reassignment.
                    if let InstructionKind::Assign {
                        target,
                        initialize: true,
                        ..
                    } = instruction.kind
                    {
                        let is_wrapper = function
                            .locals
                            .get(target.0 as usize)
                            .is_some_and(|local| self.is_borrow_option(&local.ty));
                        if is_wrapper && !borrow_option_initializers.insert(target) {
                            push(
                                &mut errors,
                                id,
                                Some(block_id),
                                "borrow Option local has more than one initialization site",
                            );
                        }
                    }
                    validate_extract_consumption(
                        function,
                        &block.instructions[instruction_index..],
                        &mut errors,
                        id,
                        block_id,
                    );
                    if let Some(loan) = instruction.kind.loan() {
                        if !loans.insert(loan) {
                            push(
                                &mut errors,
                                id,
                                Some(block_id),
                                "loan ID is defined more than once",
                            );
                        }
                    }
                    if let Some(value) = instruction.output {
                        if matches!(instruction.kind, InstructionKind::Load { .. }) {
                            if let Some(slot) = read_only.get_mut(value.0 as usize) {
                                *slot = true;
                            }
                        }
                        define_value(value, &mut defined, &mut errors, id, block_id);
                    }
                }
                if invalid_span {
                    push(
                        &mut errors,
                        id,
                        Some(block_id),
                        "reversed instruction, terminator or operand span",
                    );
                }
                validate_terminator(self, function, &block.terminator, &mut errors, id, block_id);
            }
            if defined.contains(&false) {
                push(&mut errors, id, None, "some value IDs have no definition");
            }
            scoped_string::validate(self, function, id, heap_strings, &mut errors);
            validate_operand_escapes(
                self,
                function,
                id,
                heap_strings,
                taken,
                &mut read_only,
                &mut errors,
            );
        }
        errors
    }
}

pub(crate) fn push(
    errors: &mut Vec<ValidationError>,
    function: FunctionId,
    block: Option<BlockId>,
    message: impl Into<String>,
) {
    errors.push(ValidationError {
        function: Some(function),
        block,
        message: message.into(),
    });
}

fn define_value(
    value: ValueId,
    defined: &mut [bool],
    errors: &mut Vec<ValidationError>,
    id: FunctionId,
    block: BlockId,
) {
    match defined.get_mut(value.0 as usize) {
        None => push(
            errors,
            id,
            Some(block),
            format!("value {:?} is out of range", value),
        ),
        Some(true) => push(
            errors,
            id,
            Some(block),
            format!("value {:?} is defined more than once", value),
        ),
        Some(slot) => *slot = true,
    }
}

pub(crate) fn operand_type<'a>(
    program: &'a Program,
    function: &'a Function,
    operand: &Operand,
    errors: &mut Vec<ValidationError>,
    id: FunctionId,
    block: BlockId,
) -> Option<Type> {
    let ty = match operand.source {
        Source::Local(local) => function.locals.get(local.0 as usize).map(|l| l.ty.clone()),
        Source::Value(value) => function.values.get(value.0 as usize).cloned(),
        Source::Function(target) => program
            .functions
            .get(target.0 as usize)
            .map(|f| Type::Function(f.signature.clone())),
    };
    if ty.is_none() {
        push(
            errors,
            id,
            Some(block),
            format!("operand source {:?} is out of range", operand.source),
        );
    }
    if matches!(operand.source, Source::Function(_)) && operand.mode != UseMode::Read {
        push(
            errors,
            id,
            Some(block),
            "function reference must use Read mode",
        );
    }
    ty
}

pub(crate) fn output_type(function: &Function, output: Option<ValueId>) -> Option<&Type> {
    output.and_then(|id| function.values.get(id.0 as usize))
}

/// Each successful lookup creates a new owned string inside Some.
pub(crate) fn is_host_string_input(function: &Function) -> bool {
    is_host_import(function)
        && matches!(
            (
                function.path.module[1].as_str(),
                function.path.name.as_str()
            ),
            ("memobits:http", "body")
                | ("memobits:console", "read_line")
                | ("memobits:args" | "memobits:env" | "memobits:fs_read", "get")
        )
}

pub fn is_host_import(function: &Function) -> bool {
    function.path.module.len() == 2 && function.path.module[0] == HOST_IMPORT_MODULE
}
