use memobits_ir::{InstructionKind, Program};

/// Check applicability without cloning a program that has no literal indices.
pub fn has_fixed_index(program: &Program) -> bool {
    program.functions.iter().any(|f| {
        f.blocks
            .iter()
            .any(|block| (1..block.instructions.len()).any(|i| f.fixed_index_in_bounds(block, i)))
    })
}

/// Preserve the base, loan, access mode and address calculation. The IR
/// verifier independently rejects any stale proof before emission.
pub fn fixed_indices(program: &mut Program) {
    for f in &mut program.functions {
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
}
