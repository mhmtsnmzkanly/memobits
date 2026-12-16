//! Experimental loan liveness over validated reference IR.

mod check;
mod diagnostics;
mod liveness;
mod place;
mod provenance;

use check::{check_instruction, check_terminator};
use diagnostics::{diagnostic, Explain, Pending};
use liveness::{is_reference, liveness, reachable};
use memobits_diagnostics::{Diagnostic, Span};
use memobits_ir::{Function, InstructionKind, Program};
use provenance::{
    active_loans, constants, intermediate_addresses, provenance, transfer_provenance,
};
use std::collections::HashMap;

/// Check reference lifetimes and aliasing over valid IR.
///
/// This is a separate experimental pass from `check_moves`; callers that need
/// both availability and loan checking should run both passes.
pub fn check_loans(program: &Program) -> Vec<Diagnostic> {
    if let Err(errors) = program.validate() {
        let mut diagnostics = Vec::new();
        for error in errors {
            let function = error
                .function
                .and_then(|id| program.functions.get(id.0 as usize));
            let unsupported_result = error
                .message
                .contains("function result type cannot be a reference");
            let unsupported_call_result = function.is_some_and(|function| {
                function
                    .blocks
                    .iter()
                    .flat_map(|block| &block.instructions)
                    .any(|instruction| {
                        matches!(instruction.kind, InstructionKind::Call { .. })
                            && instruction.output.is_some_and(|output| {
                                function
                                    .values
                                    .get(output.0 as usize)
                                    .is_some_and(is_reference)
                            })
                    })
            });
            diagnostics.push(
                diagnostic(
                    if unsupported_result || unsupported_call_result {
                        6
                    } else {
                        3
                    },
                    function.map(|function| function.span),
                    if unsupported_result || unsupported_call_result {
                        "reference returns are not supported by loan checking".to_owned()
                    } else {
                        format!("invalid typed IR: {}", error.message)
                    },
                )
                .diagnostic,
            );
        }
        return diagnostics;
    }

    loans_in(super::Checked(program))
}

pub(super) fn loans_in(super::Checked(program): super::Checked<'_>) -> Vec<Diagnostic> {
    program
        .functions
        .iter()
        .flat_map(|function| check_function(program, function))
        .collect()
}

fn check_function(program: &Program, function: &Function) -> Vec<Diagnostic> {
    let reachable = reachable(function);
    let liveness = liveness(function, &reachable);
    let consts = constants(function);
    let intermediates = intermediate_addresses(function);
    let (inputs, infos) = provenance(program, function, &reachable);
    let explain = Explain {
        function,
        program,
        inputs: &inputs,
        consts: &consts,
        reachable: &reachable,
    };
    let mut diagnostics: Vec<Pending> = Vec::new();

    for (block_index, block) in function.blocks.iter().enumerate() {
        if !reachable[block_index] {
            continue;
        }
        let mut state = inputs[block_index].clone();
        for (instruction_index, instruction) in block.instructions.iter().enumerate() {
            let before = active_loans(
                &state,
                &liveness.before[block_index][instruction_index],
                &infos,
            );
            let mut after_state = state.clone();
            transfer_provenance(
                program,
                function,
                instruction,
                &mut after_state,
                None,
                &consts,
            );
            let after = active_loans(
                &after_state,
                &liveness.after[block_index][instruction_index],
                &infos,
            );
            let first = diagnostics.len();
            check_instruction(
                program,
                function,
                instruction,
                &state,
                &before,
                &after,
                &infos,
                &consts,
                &intermediates,
                &mut diagnostics,
            );
            explain.attach(&mut diagnostics[first..], block_index, instruction_index);
            // Conflict diagnostics need the incoming state until this point.
            state = after_state;
        }
        let first = diagnostics.len();
        check_terminator(
            program,
            function,
            block,
            &state,
            &liveness.terminator[block_index],
            &infos,
            &mut diagnostics,
        );
        explain.attach(
            &mut diagnostics[first..],
            block_index,
            block.instructions.len(),
        );
    }
    // One conflict can be reached through several operands or loan paths;
    // report each primary location once.
    let mut winner: HashMap<(u16, Option<Span>), usize> = HashMap::new();
    for (index, pending) in diagnostics.iter().enumerate() {
        let key = (pending.diagnostic.code.number(), pending.diagnostic.span);
        match winner.get(&key) {
            Some(&old) if diagnostics[old].preferred || !pending.preferred => {}
            _ => {
                winner.insert(key, index);
            }
        }
    }
    diagnostics
        .into_iter()
        .enumerate()
        .filter(|(index, pending)| {
            winner[&(pending.diagnostic.code.number(), pending.diagnostic.span)] == *index
        })
        .map(|(_, pending)| pending.diagnostic)
        .collect()
}

#[cfg(test)]
mod tests {
    use super::place::{steps_may_overlap, Step};

    #[test]
    fn variant_steps_overlap_across_variants_but_not_across_fields() {
        // Different variants share the payload storage.
        assert!(steps_may_overlap(Step::Variant(0, 0), Step::Variant(1, 0)));
        assert!(steps_may_overlap(Step::Variant(0, 1), Step::Variant(1, 0)));
        // One variant's payload fields are distinct storage.
        assert!(steps_may_overlap(Step::Variant(2, 1), Step::Variant(2, 1)));
        assert!(!steps_may_overlap(Step::Variant(2, 0), Step::Variant(2, 1)));
        // Fields, constants and variants never compare equal to each other.
        assert!(steps_may_overlap(Step::Variant(0, 0), Step::Field(0)));
        assert!(!steps_may_overlap(Step::Field(0), Step::Field(1)));
    }
}
