//! Ordered, opt-in passes. A failed revision never replaces the checked input.
mod bounds;
pub use bounds::{fixed_indices, has_fixed_index};
mod inline;
pub use inline::{has_inline_candidate, inline_comparisons};
mod buffers;
mod collections;
mod loops;
mod repeated;
mod scalar;
use memobits_diagnostics::{Category, Diagnostic, DiagnosticCode, Severity};
use memobits_ir::{Function, Instruction, InstructionKind, Operand, Program, Source};
pub use scalar::{constants, dead_code, has_return_copy, return_copies, select_scalar};

/// Internal compiler passes must preserve entry indices, source provenance,
/// observable behavior, cleanup and evaluation order.
pub type Pass = fn(&mut Program);

/// An empty selection follows the original backend path without cloning.
pub fn emit(
    program: &Program,
    output: super::Output<'_>,
    options: &memobits_wasm::CompileOptions,
    component: bool,
    passes: &[Pass],
) -> Result<memobits_wasm::Compiled, Vec<Diagnostic>> {
    emit_cached(program, output, options, component, passes, None)
}

// Nominal IDs in signatures resolve through the whole table, including nested fields.
fn same_declarations(input: &Program, candidate: &Program) -> bool {
    input.types == candidate.types
        && input.functions.len() == candidate.functions.len()
        && input
            .functions
            .iter()
            .zip(&candidate.functions)
            .all(|(a, b)| a.path == b.path && a.signature == b.signature)
}

/// The optional cache sees the verified program after all passes.
pub fn emit_cached(
    program: &Program,
    output: super::Output<'_>,
    options: &memobits_wasm::CompileOptions,
    component: bool,
    passes: &[Pass],
    cache: Option<&mut memobits_wasm::BodyCache>,
) -> Result<memobits_wasm::Compiled, Vec<Diagnostic>> {
    let abi = if component {
        memobits_wasm::ExportAbi::Component
    } else {
        memobits_wasm::ExportAbi::Package
    };
    if passes.is_empty() {
        return memobits_wasm::compile_core_cached(program, output, options, abi, cache);
    }
    let mut verifier = PassVerifier::new(program)?;
    let mut candidate = program.clone();
    for pass in passes {
        pass(&mut candidate);
        verifier.check(&candidate)?;
        let unchanged = |id: memobits_ir::FunctionId| {
            let index = id.0 as usize;
            program
                .functions
                .get(index)
                .zip(candidate.functions.get(index))
                .is_some_and(|(old, new)| old.path == new.path && old.signature == new.signature)
        };
        let preserved = match output {
            super::Output::Application(entry) => unchanged(entry),
            super::Output::Library(exports) | super::Output::Session(exports) => {
                exports.values().copied().all(unchanged)
            }
        };
        if !preserved || !same_declarations(program, &candidate) {
            return Err(vec![Diagnostic::new(
                DiagnosticCode::new(Category::StaticOperation, 900).unwrap(),
                Severity::Error,
                if preserved {
                    "invalid IR: optimization changed the declaration layout"
                } else {
                    "invalid IR: pass changed an export identity or signature"
                },
            )]);
        }
    }
    memobits_wasm::compile_core_cached(&candidate, output, options, abi, cache)
}

/// A zero effect mask alone does not permit deletion. Local writes, capture,
/// loans, allocation, divergence and cleanup all require separate reasoning.
pub fn discardable(instruction: &Instruction) -> bool {
    use memobits_ir::Constant;
    matches!(
        instruction.kind,
        InstructionKind::Constant(
            Constant::Integer(_) | Constant::Float(_) | Constant::Bool(_) | Constant::Unit
        )
    )
}

fn verify(program: &Program) -> Result<(), Vec<Diagnostic>> {
    memobits_wasm::validate_input(program)?;
    verify_dominance(program)
}

// Only a fully verified immutable input can supply dominance facts. A
// failed candidate is never promoted, even if ownership checking succeeded.
struct PassVerifier<'a>(memobits_ownership::OwnershipCache<'a>);

impl<'a> PassVerifier<'a> {
    fn new(input: &'a Program) -> Result<Self, Vec<Diagnostic>> {
        let mut verifier = Self(memobits_ownership::OwnershipCache::new(input));
        verifier.check(input)?;
        Ok(verifier)
    }

    fn check(&mut self, program: &Program) -> Result<(), Vec<Diagnostic>> {
        memobits_wasm::validate_revision(program, Some(&mut self.0))?;
        check_dominance(program, |index| self.0.reused(index))
    }
}

fn verify_dominance(program: &Program) -> Result<(), Vec<Diagnostic>> {
    check_dominance(program, |_| false)
}

fn check_dominance(
    program: &Program,
    reused: impl Fn(usize) -> bool,
) -> Result<(), Vec<Diagnostic>> {
    for (index, function) in program.functions.iter().enumerate() {
        if !reused(index) && !dominance(function) {
            let mut error = Diagnostic::new(
                DiagnosticCode::new(Category::StaticOperation, 900).unwrap(),
                Severity::Error,
                "invalid IR: a value definition does not dominate its use",
            );
            error.span = Some(function.span);
            return Err(vec![error]);
        }
    }
    Ok(())
}

// Compute immediate dominators in reverse postorder. Keep only one parent
// per block and avoid recursive traversal on deep source programs.
fn dominance(function: &Function) -> bool {
    let n = function.blocks.len();
    // A single block has no cross-block uses. Keep the same strict
    // instruction-order proof without building a dominator tree.
    if n == 1 {
        return check_uses(function, [0], &[], &[]);
    }
    let root = function.entry.0 as usize;
    let mut predecessors = vec![Vec::new(); n];
    let mut seen = vec![false; n];
    let mut order = Vec::with_capacity(n);
    let mut stack = vec![(root, false)];
    while let Some((b, returning)) = stack.pop() {
        if returning {
            order.push(b);
            continue;
        }
        if std::mem::replace(&mut seen[b], true) {
            continue;
        }
        stack.push((b, true));
        for edge in function.blocks[b].terminator.kind.edges() {
            let child = edge.target.0 as usize;
            predecessors[child].push(b);
            stack.push((child, false));
        }
    }
    order.reverse();
    let mut rank = vec![0; n];
    for (position, &b) in order.iter().enumerate() {
        rank[b] = position;
    }
    let mut parent = vec![None; n];
    parent[root] = Some(root);
    loop {
        let mut changed = false;
        for &b in order.iter().skip(1) {
            let mut incoming = predecessors[b]
                .iter()
                .copied()
                .filter(|&p| parent[p].is_some());
            let Some(mut common) = incoming.next() else {
                continue;
            };
            for mut other in incoming {
                while common != other {
                    if rank[common] > rank[other] {
                        common = parent[common].unwrap();
                    } else {
                        other = parent[other].unwrap();
                    }
                }
            }
            if parent[b] != Some(common) {
                parent[b] = Some(common);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    check_uses(function, order, &rank, &parent)
}

fn check_uses(
    function: &Function,
    order: impl IntoIterator<Item = usize>,
    rank: &[usize],
    parent: &[Option<usize>],
) -> bool {
    let mut definitions = vec![None; function.values.len()];
    for (b, block) in function.blocks.iter().enumerate() {
        for id in &block.parameters {
            definitions[id.0 as usize] = Some((b, 0));
        }
        for (i, instruction) in block.instructions.iter().enumerate() {
            if let Some(id) = instruction.output {
                definitions[id.0 as usize] = Some((b, i + 1));
            }
        }
    }
    for b in order {
        let block = &function.blocks[b];
        let available = |operand: &Operand, position: usize| {
            let Source::Value(id) = operand.source else {
                return true;
            };
            let Some((origin, at)) = definitions[id.0 as usize] else {
                return false;
            };
            if origin == b {
                return at < position;
            }
            let mut cursor = b;
            while rank[cursor] > rank[origin] {
                cursor = parent[cursor].unwrap();
            }
            cursor == origin
        };
        let mut valid = true;
        for (i, instruction) in block.instructions.iter().enumerate() {
            instruction
                .kind
                .for_each_operand(|op| valid &= available(op, i + 1));
        }
        block
            .terminator
            .kind
            .for_each_operand(|op| valid &= available(op, block.instructions.len() + 1));
        if !valid {
            return false;
        }
    }
    true
}

#[cfg(test)]
mod tests {
    use super::*;
    use memobits_ir::{Constant, TerminatorKind};

    #[test]
    fn a_single_block_still_requires_definition_before_use() {
        let parsed = memobits_syntax::parse(
            memobits_diagnostics::SourceId(1),
            "fn answer() -> i32 { 6 * 7 }",
        );
        let mut p =
            memobits_analysis::lower_module(&parsed.module, "fixture", &["main".into()]).unwrap();
        let f = &mut p.functions[0];
        assert_eq!(f.blocks.len(), 1);
        assert!(dominance(f));
        f.blocks[0].instructions.reverse();
        assert!(!dominance(f));
    }

    #[test]
    fn a_branch_local_value_cannot_replace_a_join_parameter() {
        let parsed = memobits_syntax::parse(
            memobits_diagnostics::SourceId(1),
            "fn choose(flag: bool) -> i32 { if flag { 42 } else { 17 } }",
        );
        let mut p =
            memobits_analysis::lower_module(&parsed.module, "fixture", &["main".into()]).unwrap();
        let baseline = p.clone();
        let mut verifier = PassVerifier::new(&baseline).unwrap();
        verifier.check(&p).unwrap();
        assert!(verifier.0.reused(0));
        let function = &mut p.functions[0];
        assert!(dominance(function));
        let branch_value = function
            .blocks
            .iter()
            .flat_map(|b| &b.instructions)
            .find_map(|i| match &i.kind {
                InstructionKind::Constant(Constant::Integer(n)) if n == "42" => i.output,
                _ => None,
            })
            .unwrap();
        let result = function
            .blocks
            .iter_mut()
            .find_map(|b| match &mut b.terminator.kind {
                TerminatorKind::Return(Some(operand)) => Some(operand),
                _ => None,
            })
            .unwrap();
        result.source = Source::Value(branch_value);
        assert!(!dominance(function));
        assert!(p.validate().is_ok());
        let mut structural = memobits_ir::VerificationCache::new(&baseline);
        structural.validate(&baseline).unwrap();
        structural.validate(&p).unwrap();
        let errors = check_dominance(&p, |i| structural.reused(i)).unwrap_err();
        assert!(errors[0].message.contains("dominate"));
        for _ in 0..2 {
            assert_eq!(verifier.check(&p), verify(&p));
            assert!(!verifier.0.reused(0));
        }
        assert!(PassVerifier::new(&p).is_err());
        assert!(emit_optimized(
            &p,
            crate::Output::Application(memobits_ir::FunctionId(0)),
            &Default::default(),
            false,
            None,
        )
        .err()
        .unwrap()[0]
            .message
            .contains("dominate"));
    }
}

mod planner;
pub use planner::{
    emit_optimized, emit_planned, emit_with_plan, optimize, Optimization, OptimizationCache,
    PlanInputs,
};
