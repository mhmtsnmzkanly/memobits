//! Move and reference-handle availability over typed IR control flow.
use memobits_diagnostics::{Category, Diagnostic, DiagnosticCode, Severity, Span};
use memobits_ir::{
    ArrayInit, Block, Edge, Function, Instruction, InstructionKind, LocalId, Operand, Program,
    Source, TerminatorKind, UseMode, ValidatedProgram,
};
use std::collections::VecDeque;

mod loans;
mod parallel;
pub use loans::check_loans;

/// Shared ownership gate for executable IR.
///
/// Availability and loan conflicts are checked independently. Structural failures
/// are reported only once. Source and backend reference support are separate gates.
pub fn check_ownership(program: &Program) -> Vec<Diagnostic> {
    let checked = match validate(program) {
        Ok(checked) => checked,
        Err(errors) => return errors,
    };
    check_validated_ownership(checked)
}

/// Run both ownership analyses on the exact revision validated by the caller.
pub fn check_validated_ownership(checked: ValidatedProgram<'_>) -> Vec<Diagnostic> {
    memobits_diagnostics::compiler_phase!(Ownership);
    if let Some(diagnostics) = parallel::check(checked.program()) {
        return diagnostics;
    }
    let mut diagnostics = moves_in(checked);
    diagnostics.extend(loans::loans_in(checked));
    diagnostics
}

/// Check local availability after moves. Primitive values are copied implicitly
/// (lowering reads them), so only aggregates and handles are consumed.
/// Borrow and share check availability without consuming their source.
/// Structural IR failures are reported as BE003 before move analysis runs.
pub fn check_moves(program: &Program) -> Vec<Diagnostic> {
    validate(program)
        .map(moves_in)
        .unwrap_or_else(|errors| errors)
}

fn validate(program: &Program) -> Result<ValidatedProgram<'_>, Vec<Diagnostic>> {
    program
        .validated()
        .map_err(|errors| invalid_ir(program, errors))
}

fn invalid_ir(program: &Program, errors: Vec<memobits_ir::ValidationError>) -> Vec<Diagnostic> {
    errors
        .into_iter()
        .map(|error| {
            let span = error
                .function
                .and_then(|id| program.functions.get(id.0 as usize))
                .map(|function| function.span);
            diagnostic(3, span, format!("invalid typed IR: {}", error.message))
        })
        .collect()
}

fn moves_in(checked: ValidatedProgram<'_>) -> Vec<Diagnostic> {
    let program = checked.program();
    let mut diagnostics = Vec::new();
    for function in &program.functions {
        diagnostics.extend(check_function(function));
    }
    diagnostics
}

fn diagnostic(number: u16, span: Option<Span>, message: impl Into<String>) -> Diagnostic {
    let mut diagnostic = Diagnostic::new(
        DiagnosticCode::new(Category::Borrow, number).expect("static BE code"),
        Severity::Error,
        message,
    );
    diagnostic.span = span;
    diagnostic
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Availability {
    Available,
    Unavailable,
    Mixed,
}

fn check_function(function: &Function) -> Vec<Diagnostic> {
    let mut diagnostics = Vec::new();
    let mut edge_scratch = Vec::new();
    for (block, state) in function
        .blocks
        .iter()
        .zip(block_entry_availability(function))
    {
        if let Some(mut state) = state {
            transfer_block(
                function,
                block,
                &mut state,
                &mut edge_scratch,
                Some(&mut diagnostics),
                |_, _| {},
            );
        }
    }
    diagnostics
}

/// Availability on the incoming paths of each reachable block. Before a
/// block receives its first incoming state, it has no facts to join.
fn block_entry_availability(function: &Function) -> Vec<Option<Vec<Availability>>> {
    let slots = function.locals.len() + function.values.len();
    let mut initial = vec![Availability::Unavailable; slots];
    for local in &function.parameter_locals {
        initial[local.0 as usize] = Availability::Available;
    }

    let entry = function.entry.0 as usize;
    let mut states = vec![None; function.blocks.len()];
    states[entry] = Some(initial);
    let mut pending = VecDeque::from([entry]);
    let mut queued = vec![false; function.blocks.len()];
    queued[entry] = true;
    let mut edge_scratch = Vec::new();
    let mut state = Vec::new();
    while let Some(index) = pending.pop_front() {
        queued[index] = false;
        state.clone_from(
            states[index]
                .as_ref()
                .expect("queued block has incoming facts"),
        );
        transfer_block(
            function,
            &function.blocks[index],
            &mut state,
            &mut edge_scratch,
            None,
            |edge, after| {
                let target = edge.target.0 as usize;
                let changed = match &mut states[target] {
                    Some(incoming) => join_availability(incoming, after),
                    empty @ None => {
                        *empty = Some(after.to_vec());
                        true
                    }
                };
                if changed && !queued[target] {
                    pending.push_back(target);
                    queued[target] = true;
                }
            },
        );
    }
    states
}

/// Apply the same transfers during convergence and diagnostic replay.
/// Each successor gets its own state after consuming its edge operands and
/// binding its parameters. A return consumes its result in the supplied state.
fn transfer_block(
    function: &Function,
    block: &Block,
    state: &mut [Availability],
    edge_scratch: &mut Vec<Availability>,
    mut diagnostics: Option<&mut Vec<Diagnostic>>,
    mut successor: impl FnMut(&Edge, &[Availability]),
) {
    for instruction in &block.instructions {
        transfer_instruction(instruction, state, diagnostics.as_deref_mut(), function);
    }

    let mut transfer_successor =
        |edge, state: &mut [Availability], diagnostics: &mut Option<&mut Vec<Diagnostic>>| {
            transfer_edge(edge, state, diagnostics.as_deref_mut(), function);
            successor(edge, state);
        };
    match &block.terminator.kind {
        TerminatorKind::Goto(edge) => transfer_successor(edge, state, &mut diagnostics),
        TerminatorKind::Branch {
            condition,
            then_edge,
            else_edge,
        } => {
            transfer_operand(condition, state, diagnostics.as_deref_mut(), function);
            edge_scratch.clear();
            edge_scratch.extend_from_slice(state);
            transfer_successor(then_edge, edge_scratch, &mut diagnostics);
            transfer_successor(else_edge, state, &mut diagnostics);
        }
        TerminatorKind::Switch {
            tag,
            targets,
            default,
            ..
        } => {
            transfer_operand(tag, state, diagnostics.as_deref_mut(), function);
            for edge in targets.iter().map(|(_, edge)| edge).chain(default) {
                edge_scratch.clear();
                edge_scratch.extend_from_slice(state);
                transfer_successor(edge, edge_scratch, &mut diagnostics);
            }
        }
        TerminatorKind::Return(Some(value)) => {
            transfer_operand(value, state, diagnostics, function);
        }
        TerminatorKind::Return(None) | TerminatorKind::Unreachable => {}
    }
}

fn join_availability(current: &mut [Availability], incoming: &[Availability]) -> bool {
    let mut changed = false;
    for (here, there) in current.iter_mut().zip(incoming) {
        if *here != *there && *here != Availability::Mixed {
            *here = Availability::Mixed;
            changed = true;
        }
    }
    changed
}

fn transfer_instruction(
    instruction: &Instruction,
    state: &mut [Availability],
    mut diagnostics: Option<&mut Vec<Diagnostic>>,
    function: &Function,
) {
    match &instruction.kind {
        InstructionKind::InitConcatString { target, strings } => {
            for source in strings {
                transfer_operand(source, state, diagnostics.as_deref_mut(), function);
            }
            state[target.0 as usize] = Availability::Available;
        }
        InstructionKind::StringEquals { strings } => {
            for source in strings {
                transfer_operand(source, state, diagnostics.as_deref_mut(), function);
            }
        }
        InstructionKind::AppendString { owner, suffix } => {
            transfer_operand(owner, state, diagnostics.as_deref_mut(), function);
            transfer_operand(suffix, state, diagnostics.as_deref_mut(), function);
        }
        InstructionKind::InitInterpolatedString { target, parts } => {
            for part in parts {
                match part {
                    memobits_ir::InterpolationPart::Value(source)
                    | memobits_ir::InterpolationPart::FormattedValue(source, _) => {
                        transfer_operand(source, state, diagnostics.as_deref_mut(), function);
                    }
                    memobits_ir::InterpolationPart::Text(_) => {}
                }
            }
            state[target.0 as usize] = Availability::Available;
        }
        InstructionKind::EndStructLocal { local }
        | InstructionKind::EndStringLocal { local }
        | InstructionKind::EndListLocal { local } => {
            state[local.0 as usize] = Availability::Unavailable
        }
        InstructionKind::ListPush { target, .. }
        | InstructionKind::ListPop { target }
        | InstructionKind::ListClear { target }
        | InstructionKind::ListReserve { target, .. }
        | InstructionKind::ListTryReserve { target, .. }
        | InstructionKind::ListShrink { target }
        | InstructionKind::ListRemove { target, .. }
        | InstructionKind::ListInsert { target, .. } => {
            match &instruction.kind {
                InstructionKind::ListPush { value, .. } => {
                    transfer_operand(value, state, diagnostics.as_deref_mut(), function);
                }
                InstructionKind::ListReserve { additional, .. } => {
                    transfer_operand(additional, state, diagnostics.as_deref_mut(), function);
                }
                InstructionKind::ListTryReserve { additional, .. } => {
                    transfer_operand(additional, state, diagnostics.as_deref_mut(), function);
                }
                InstructionKind::ListRemove { index, .. } => {
                    transfer_operand(index, state, diagnostics.as_deref_mut(), function);
                }
                InstructionKind::ListInsert { index, value, .. } => {
                    transfer_operand(index, state, diagnostics.as_deref_mut(), function);
                    transfer_operand(value, state, diagnostics.as_deref_mut(), function);
                }
                _ => {}
            }
            let receiver = Operand {
                source: Source::Local(*target),
                mode: UseMode::Read,
                span: instruction.span,
            };
            transfer_operand(&receiver, state, diagnostics, function);
        }
        InstructionKind::EmptyList | InstructionKind::Constant(_) => {}
        InstructionKind::Capture(operand)
        | InstructionKind::DropLocal { value: operand }
        | InstructionKind::Assert { condition: operand } => {
            transfer_operand(operand, state, diagnostics, function)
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
            transfer_operand(source, state, diagnostics.as_deref_mut(), function);
            transfer_operand(offset, state, diagnostics, function);
        }
        InstructionKind::StringSearch {
            source,
            needle,
            start,
            ..
        } => {
            transfer_operand(source, state, diagnostics.as_deref_mut(), function);
            transfer_operand(needle, state, diagnostics.as_deref_mut(), function);
            if let Some(start) = start {
                transfer_operand(start, state, diagnostics, function);
            }
        }
        InstructionKind::StringSlice { source, start, end } => {
            let mut diagnostics = diagnostics;
            transfer_operand(source, state, diagnostics.as_deref_mut(), function);
            transfer_operand(start, state, diagnostics.as_deref_mut(), function);
            transfer_operand(end, state, diagnostics, function);
        }
        InstructionKind::StringView {
            source,
            start,
            end,
            error,
            ..
        } => {
            let mut diagnostics = diagnostics;
            transfer_operand(source, state, diagnostics.as_deref_mut(), function);
            transfer_operand(start, state, diagnostics.as_deref_mut(), function);
            transfer_operand(end, state, diagnostics.as_deref_mut(), function);
            if let Some(error) = error {
                transfer_operand(error, state, diagnostics, function);
            }
        }
        InstructionKind::ListLen { source }
        | InstructionKind::ListCapacity { source }
        | InstructionKind::Copy { source }
        | InstructionKind::StringLen { source } => {
            transfer_operand(source, state, diagnostics, function);
        }
        InstructionKind::Borrow { owner, .. } => {
            transfer_operand(owner, state, diagnostics, function)
        }
        InstructionKind::ElementAddr { base, index, .. } => {
            let mut diagnostics = diagnostics;
            transfer_operand(base, state, diagnostics.as_deref_mut(), function);
            transfer_operand(index, state, diagnostics, function);
        }
        InstructionKind::FieldAddr { base, .. }
        | InstructionKind::VariantAddr { base, .. }
        | InstructionKind::Extract { base, .. }
        | InstructionKind::EnumTag { base }
        | InstructionKind::VariantExtract { base, .. } => {
            transfer_operand(base, state, diagnostics, function)
        }
        InstructionKind::StructNew { fields, .. } => {
            let mut diagnostics = diagnostics;
            for field in fields {
                transfer_operand(field, state, diagnostics.as_deref_mut(), function);
            }
        }
        InstructionKind::EnumNew { payload, .. } => {
            let mut diagnostics = diagnostics;
            for operand in payload {
                transfer_operand(operand, state, diagnostics.as_deref_mut(), function);
            }
        }
        InstructionKind::ArrayNew { init } => {
            if let ArrayInit::Elements(elements) = init {
                let mut diagnostics = diagnostics;
                for element in elements {
                    transfer_operand(element, state, diagnostics.as_deref_mut(), function);
                }
            }
        }
        InstructionKind::Load { reference } => {
            transfer_operand(reference, state, diagnostics, function)
        }
        InstructionKind::ReplaceStringField { target, value, .. } => {
            let mut diagnostics = diagnostics;
            transfer_operand(value, state, diagnostics.as_deref_mut(), function);
            let owner = Operand {
                source: Source::Local(*target),
                mode: UseMode::Read,
                span: instruction.span,
            };
            transfer_operand(&owner, state, diagnostics, function);
        }
        InstructionKind::SwapPlaces { left, right } => {
            let mut diagnostics = diagnostics;
            transfer_operand(left, state, diagnostics.as_deref_mut(), function);
            transfer_operand(right, state, diagnostics, function);
        }
        InstructionKind::Store { reference, value } => {
            let mut diagnostics = diagnostics;
            transfer_operand(reference, state, diagnostics.as_deref_mut(), function);
            transfer_operand(value, state, diagnostics, function);
        }
        InstructionKind::Unary { operand, .. } => {
            transfer_operand(operand, state, diagnostics, function)
        }
        InstructionKind::Cast { value, .. } | InstructionKind::CharFromU32 { value } => {
            transfer_operand(value, state, diagnostics, function)
        }
        InstructionKind::Binary { left, right, .. } => {
            let mut diagnostics = diagnostics;
            transfer_operand(left, state, diagnostics.as_deref_mut(), function);
            transfer_operand(right, state, diagnostics, function);
        }
        InstructionKind::Assign {
            target,
            value,
            initialize,
        } => {
            if !initialize && !function.locals[target.0 as usize].mutable {
                if let Some(diagnostics) = diagnostics.as_deref_mut() {
                    diagnostics.push(diagnostic(
                        4,
                        instruction.span,
                        format!(
                            "cannot assign to immutable local '{}'",
                            function.locals[target.0 as usize].name
                        ),
                    ));
                }
            }
            transfer_operand(value, state, diagnostics, function);
            state[target.0 as usize] = Availability::Available;
        }
        InstructionKind::ClosureNew { captures, .. } => {
            let mut diagnostics = diagnostics;
            for capture in captures {
                transfer_operand(capture, state, diagnostics.as_deref_mut(), function);
            }
        }
        InstructionKind::ClosureOwned { env, .. } => {
            transfer_operand(env, state, diagnostics, function);
        }
        InstructionKind::Call { callee, arguments } => {
            let mut diagnostics = diagnostics;
            transfer_operand(callee, state, diagnostics.as_deref_mut(), function);
            for argument in arguments {
                transfer_operand(argument, state, diagnostics.as_deref_mut(), function);
            }
        }
    }
    if let Some(output) = instruction.output {
        state[function.locals.len() + output.0 as usize] = Availability::Available;
    }
}

fn transfer_edge(
    edge: &Edge,
    state: &mut [Availability],
    diagnostics: Option<&mut Vec<Diagnostic>>,
    function: &Function,
) {
    let mut diagnostics = diagnostics;
    // Edge arguments evaluate left to right. Preserve their availability before
    // consuming them, then bind the target parameters simultaneously (including
    // self-edges whose arguments are also target parameters).
    let mut incoming = Vec::with_capacity(edge.arguments.len());
    for argument in &edge.arguments {
        incoming.push(match argument.source {
            Source::Local(id) => state[id.0 as usize],
            Source::Value(id) => state[function.locals.len() + id.0 as usize],
            Source::Function(_) => Availability::Available,
        });
        transfer_operand(argument, state, diagnostics.as_deref_mut(), function);
    }
    for (parameter, available) in function.blocks[edge.target.0 as usize]
        .parameters
        .iter()
        .zip(incoming)
    {
        state[function.locals.len() + parameter.0 as usize] = available;
    }
}

fn transfer_operand(
    operand: &Operand,
    state: &mut [Availability],
    diagnostics: Option<&mut Vec<Diagnostic>>,
    function: &Function,
) {
    let index = match operand.source {
        Source::Local(LocalId(index)) => index as usize,
        Source::Value(id) => function.locals.len() + id.0 as usize,
        Source::Function(_) => return,
    };
    if let Some(diagnostics) = diagnostics {
        let message = match state[index] {
            Availability::Available => None,
            Availability::Unavailable => {
                Some("is unavailable after a move or before initialization")
            }
            Availability::Mixed => {
                Some("is unavailable after a move or before initialization on some paths")
            }
        };
        if let Some(message) = message {
            let label = match operand.source {
                Source::Local(id) => format!("local '{}'", function.locals[id.0 as usize].name),
                Source::Value(id) => format!("temporary value {}", id.0),
                Source::Function(_) => unreachable!(),
            };
            diagnostics.push(diagnostic(1, operand.span, format!("{label} {message}")));
        }
    }
    if operand.mode == UseMode::Consume {
        state[index] = Availability::Unavailable;
    }
}

/// Reuse ownership checks against one immutable baseline. Validate the
/// baseline itself first. Any failure disables reuse until it passes again.
pub struct OwnershipCache<'a> {
    baseline: &'a Program,
    verification: memobits_ir::VerificationCache<'a>,
}

impl<'a> OwnershipCache<'a> {
    pub fn new(baseline: &'a Program) -> Self {
        Self {
            baseline,
            verification: memobits_ir::VerificationCache::new(baseline),
        }
    }

    pub fn validate(
        &mut self,
        program: &Program,
    ) -> Result<Vec<Diagnostic>, Vec<memobits_ir::ValidationError>> {
        if let Err(errors) = self.verification.validate(program) {
            *self = Self::new(self.baseline);
            return Err(errors);
        }
        // Moves are local. Loans also read type definitions and direct callee
        // signatures, both covered by structural dependencies.
        let diagnostics = check_changed(program, |index| self.reused(index));
        if !diagnostics.is_empty() {
            *self = Self::new(self.baseline);
        }
        Ok(diagnostics)
    }

    /// Whether this function was skipped in the last successful validation.
    pub fn reused(&self, index: usize) -> bool {
        self.verification.reused(index)
    }
}

fn check_changed(program: &Program, mut reused: impl FnMut(usize) -> bool) -> Vec<Diagnostic> {
    let mut moves = Vec::new();
    let mut loans = Vec::new();
    for (index, function) in program.functions.iter().enumerate() {
        if !reused(index) {
            moves.extend(check_function(function));
            loans.extend(loans::check_function(program, function));
        }
    }
    moves.extend(loans);
    moves
}

/// Evidence for an immutable program that passed both ownership analyses.
/// The private field prevents callers from replacing its already checked IR.
pub struct CheckedRevision(memobits_ir::VerifiedRevision);

impl CheckedRevision {
    pub fn program(&self) -> &Program {
        self.0.program()
    }

    /// Structural checks skipped relative to the supplied editor revision.
    pub fn structural_reuse(&self) -> usize {
        self.0.reused_count()
    }

    /// Function analysis depends on local IR, referenced types and
    /// direct callee signatures. Structural validation always runs first.
    pub fn check(
        program: Program,
        previous: Option<&Self>,
    ) -> Result<(Self, usize), Vec<Diagnostic>> {
        let revision = memobits_ir::VerifiedRevision::check(program, previous.map(|old| &old.0))
            .map_err(|(program, errors)| invalid_ir(&program, errors))?;
        let program = revision.program();
        // Indirect calls use the signature in local IR. Neither ownership
        // pass consults heap summaries or the set of address-taken targets.
        if previous.is_none() {
            if let Some(diagnostics) = parallel::check(program) {
                return if diagnostics.is_empty() {
                    Ok((Self(revision), 0))
                } else {
                    Err(diagnostics)
                };
            }
        }
        let mut reused = 0;
        let diagnostics = check_changed(program, |index| {
            let unchanged = revision.unchanged_inputs(index);
            reused += usize::from(unchanged);
            unchanged
        });
        if !diagnostics.is_empty() {
            return Err(diagnostics);
        }
        Ok((Self(revision), reused))
    }
}

#[cfg(test)]
mod tests {
    use super::{join_availability, Availability::*};

    #[test]
    fn availability_join_preserves_definite_states_and_marks_disagreement() {
        let mut current = [Available, Available, Unavailable, Unavailable];
        assert!(join_availability(
            &mut current,
            &[Available, Unavailable, Available, Unavailable]
        ));
        assert_eq!(current, [Available, Mixed, Mixed, Unavailable]);
        assert!(!join_availability(
            &mut current,
            &[Available, Available, Unavailable, Unavailable]
        ));
    }
}
