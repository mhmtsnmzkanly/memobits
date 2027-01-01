//! Experimental loan liveness over validated reference IR.

mod check;
mod diagnostics;
mod liveness;
#[cfg(test)]
mod metrics;
mod place;
mod provenance;

use check::{check_instruction, check_terminator, InstructionContext};
use diagnostics::{diagnostic, Explain, Pending};
#[cfg(test)]
use liveness::block_liveness;
use liveness::{fill_boundaries, is_reference, liveness, reachable};
use memobits_diagnostics::{Diagnostic, Span};
use memobits_ir::{Function, InstructionKind, Program};
use provenance::{active_loans, constants, intermediate_addresses, plan_update, provenance};
use std::collections::HashMap;

/// Check reference lifetimes and aliasing over valid IR.
///
/// This is a separate experimental pass from `check_moves`; callers that need
/// both availability and loan checking should run both passes.
pub fn check_loans(program: &Program) -> Vec<Diagnostic> {
    program.validated().map_or_else(
        |errors| {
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
            diagnostics
        },
        loans_in,
    )
}

pub(super) fn loans_in(checked: memobits_ir::ValidatedProgram<'_>) -> Vec<Diagnostic> {
    let program = checked.program();
    program
        .functions
        .iter()
        .flat_map(|function| check_function(program, function))
        .collect()
}

pub(super) fn check_function(program: &Program, function: &Function) -> Vec<Diagnostic> {
    let reachable = reachable(function);
    let mut liveness = liveness(function, &reachable);
    let consts = constants(function);
    let intermediates = intermediate_addresses(function);
    let (inputs, infos) = provenance(program, function, &reachable, &consts, Some(&liveness));
    // Entry masks are only needed while propagating facts.
    liveness.entries.clear();
    let context = InstructionContext {
        program,
        function,
        infos: &infos,
        consts: &consts,
        intermediates: &intermediates,
    };
    let explain = Explain {
        function,
        program,
        inputs: &inputs,
        consts: &consts,
        reachable: &reachable,
    };
    let mut diagnostics: Vec<Pending> = Vec::new();

    let mut rows = Vec::new();
    for (block_index, block) in function.blocks.iter().enumerate() {
        if !reachable[block_index] {
            continue;
        }
        // Only active_loans consumes instruction boundary liveness. Every
        // active entry requires a converged LoanInfo, so without any sites
        // the active sets are empty regardless of the live bits. Keep
        // replaying transport, provenance and borrowed-return checks.
        let boundaries = (!infos.is_empty())
            .then(|| fill_boundaries(function, &liveness, block_index, &mut rows));
        #[cfg(test)]
        metrics::record(|m| {
            m.live_slots += boundaries
                .unwrap_or_default()
                .iter()
                .map(|boundary| boundary.iter().filter(|live| **live).count())
                .sum::<usize>();
        });
        #[cfg(test)]
        metrics::record(|m| m.cloned_state_entries += inputs[block_index].len());
        let mut state = inputs[block_index].clone();
        let mut before = boundaries.map_or_else(Default::default, |rows| {
            active_loans(&state, &rows[0], &infos)
        });
        for (instruction_index, instruction) in block.instructions.iter().enumerate() {
            let mut update = plan_update(program, function, instruction, &state, None, &consts);
            update.exchange(&mut state);
            let after = boundaries.map_or_else(Default::default, |rows| {
                active_loans(&state, &rows[instruction_index + 1], &infos)
            });
            update.exchange(&mut state);
            let first = diagnostics.len();
            check_instruction(
                &context,
                instruction,
                &state,
                &before,
                &after,
                &mut diagnostics,
            );
            explain.attach(&mut diagnostics[first..], block_index, instruction_index);
            // Conflict diagnostics need the incoming state until this point.
            update.exchange(&mut state);
            // The next instruction has the same state and liveness boundary.
            before = after;
        }
        let first = diagnostics.len();
        check_terminator(
            program,
            function,
            block,
            &state,
            before,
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
    use memobits_diagnostics::{SourceId, Span};
    use memobits_ir::*;

    #[test]
    fn adjacent_boundaries_and_test_counts() {
        let span = Span {
            source: SourceId(0),
            start: 0,
            end: 1,
        };
        let ty = Type::Primitive(Primitive::I32);
        let operand = |source| Operand {
            source,
            mode: UseMode::Read,
            span: Some(span),
        };
        let function = Function {
            path: CanonicalFunction {
                package: "test".into(),
                module: vec!["main".into()],
                name: "boundaries".into(),
            },
            span,
            signature: Signature {
                parameters: vec![ParameterType {
                    access: Access::Owned,
                    ty: ty.clone(),
                }],
                result: Box::new(Type::Primitive(Primitive::Unit)),
                borrowed_result_source: None,
            },
            parameter_locals: vec![LocalId(0)],
            locals: vec![Local {
                name: "x".into(),
                ty: ty.clone(),
                mutable: false,
                kind: LocalKind::Ordinary,
                span,
            }],
            values: vec![ty.clone(), ty],
            blocks: vec![Block {
                parameters: vec![],
                instructions: vec![
                    Instruction {
                        span: Some(span),
                        output: Some(ValueId(0)),
                        kind: InstructionKind::Copy {
                            source: operand(Source::Local(LocalId(0))),
                        },
                    },
                    Instruction {
                        span: Some(span),
                        output: Some(ValueId(1)),
                        kind: InstructionKind::Copy {
                            source: operand(Source::Value(ValueId(0))),
                        },
                    },
                ],
                terminator: Terminator {
                    span: None,
                    kind: TerminatorKind::Return(None),
                },
            }],
            entry: BlockId(0),
        };
        let reachable = super::reachable(&function);
        let liveness = super::liveness(&function, &reachable);
        let boundaries = super::block_liveness(&function, &liveness, 0);
        assert_eq!(boundaries[0], [true, false, false]);
        assert_eq!(boundaries[1], [false, true, false]);
        assert_eq!(boundaries[2], [false, false, false]);
        assert_eq!(boundaries.len(), function.blocks[0].instructions.len() + 1);

        super::metrics::take();
        assert!(super::check_function(&Program::default(), &function).is_empty());
        let counts = super::metrics::take();
        // The two live bits above do not require stored rows during replay.
        assert_eq!(counts.live_slots, 0);
        assert_eq!(counts.convergence_rounds, 1);
        // Scalar liveness needs no reference facts, even at the terminator.
        assert_eq!(counts.cloned_state_entries, 0);
        assert_eq!(counts.active_scan_slots, 0);
    }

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
