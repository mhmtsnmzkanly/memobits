use memobits_ir::{InstructionKind, Program};

/// Check applicability without cloning a program that has no literal indices.
pub fn has_fixed_index(program: &Program) -> bool {
    program.functions.iter().any(|f| {
        f.blocks
            .iter()
            .any(|block| (1..block.instructions.len()).any(|i| f.fixed_index_in_bounds(block, i)))
    })
}

// The public query also recognizes existing valid proofs. Only a check
// that is still present can contribute savings to the automatic planner.
pub(super) fn indices(program: &[memobits_ir::Function]) -> impl Iterator<Item = usize> + '_ {
    program.iter().flat_map(|f| {
        f.blocks.iter().flat_map(move |block| {
            (1..block.instructions.len()).filter(move |&i| {
                matches!(
                    block.instructions[i].kind,
                    InstructionKind::ElementAddr {
                        bounds_proven: false,
                        ..
                    }
                ) && f.fixed_index_in_bounds(block, i)
            })
        })
    })
}

/// Preserve the base, loan, access mode and address calculation. The IR
/// verifier independently rejects any stale proof before emission.
pub fn fixed_indices(program: &mut Program) {
    program.functions.iter_mut().for_each(prove);
}

pub(super) fn prove(f: &mut memobits_ir::Function) {
    for b in 0..f.blocks.len() {
        for i in 1..f.blocks[b].instructions.len() {
            if f.fixed_index_in_bounds(&f.blocks[b], i) {
                if let InstructionKind::ElementAddr { bounds_proven, .. } =
                    &mut f.blocks[b].instructions[i].kind
                {
                    *bounds_proven = true;
                }
            }
        }
    }
}
