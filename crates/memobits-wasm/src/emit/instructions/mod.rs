//! Per-instruction emission, split by instruction family.
use super::*;

mod calls;
mod lifetime;
mod lists;
mod places;
mod scalar;
mod strings;

pub(super) struct EmitCtx<'a> {
    pub(super) body: &'a mut wasm_encoder::Function,
    pub(super) function: &'a Function,
    pub(super) param_count: u32,
    pub(super) scratch64: u32,
    pub(super) power_count: u32,
    pub(super) search_scratch: u32,
    pub(super) cleanup_base: u32,
    pub(super) indices: &'a BTreeMap<u32, u32>,
    pub(super) values: &'a FunctionValues<'a>,
    pub(super) layout: &'a FrameLayout<'a>,
    pub(super) frame: Option<FrameState>,
    pub(super) strings: &'a BTreeMap<&'a [u8], u32>,
    pub(super) heap_locals: &'a HashSet<LocalId>,
    pub(super) type_definitions: &'a [TypeDef],
    pub(super) heap_helpers: Option<crate::string_heap::Helpers>,
    pub(super) utf8: Option<(u32, &'a Program)>,
    pub(super) fmt: crate::interpolation::Helpers,
    pub(super) traps: &'a mut Traps,
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn compile_instruction(
    body: &mut wasm_encoder::Function,
    instruction: &Instruction,
    redundant_index_check: bool,
    loop_latch: bool,
    destination: Option<LocalId>,
    function: &Function,
    param_count: u32,
    scratch64: u32,
    power_count: u32,
    search_scratch: u32,
    cleanup_base: u32,
    indices: &BTreeMap<u32, u32>,
    values: &FunctionValues,
    layout: &FrameLayout,
    frame: Option<FrameState>,
    strings: &BTreeMap<&[u8], u32>,
    heap_locals: &HashSet<LocalId>,
    type_definitions: &[TypeDef],
    heap_helpers: Option<crate::string_heap::Helpers>,
    utf8: Option<(u32, &Program)>,
    fmt: crate::interpolation::Helpers,
    traps: &mut Traps,
) -> Result<(), String> {
    let output = destination.map(|local| param_count + local.0).or_else(|| {
        instruction
            .output
            .map(|id| value_local(function, param_count, id))
    });
    let mut ctx = EmitCtx {
        body,
        function,
        param_count,
        scratch64,
        power_count,
        search_scratch,
        cleanup_base,
        indices,
        values,
        layout,
        frame,
        strings,
        heap_locals,
        type_definitions,
        heap_helpers,
        utf8,
        fmt,
        traps,
    };
    match &instruction.kind {
        InstructionKind::Assert { .. }
        | InstructionKind::DropLocal { .. }
        | InstructionKind::EndStructLocal { .. }
        | InstructionKind::EndStringLocal { .. }
        | InstructionKind::EndListLocal { .. }
        | InstructionKind::Capture(_)
        | InstructionKind::Copy { .. } => lifetime::compile(&mut ctx, instruction, output),

        InstructionKind::Constant(_)
        | InstructionKind::Unary { .. }
        | InstructionKind::Cast { .. }
        | InstructionKind::Binary { .. } => scalar::compile(&mut ctx, instruction, output),

        InstructionKind::InitInterpolatedString { .. }
        | InstructionKind::StringEquals { .. }
        | InstructionKind::InitConcatString { .. }
        | InstructionKind::AppendString { .. }
        | InstructionKind::ValidateUtf8 { .. }
        | InstructionKind::StringLen { .. }
        | InstructionKind::StringSearch { .. }
        | InstructionKind::StringIsCharBoundary { .. }
        | InstructionKind::StringScalarRead { .. }
        | InstructionKind::StringScalarAt { .. }
        | InstructionKind::StringNextScalar { .. }
        | InstructionKind::StringView { .. }
        | InstructionKind::StringSlice { .. }
        | InstructionKind::StringByteAt { .. }
        | InstructionKind::CharFromU32 { .. } => strings::compile(&mut ctx, instruction, output),

        InstructionKind::ListPush { .. }
        | InstructionKind::EmptyList
        | InstructionKind::ListClear { .. }
        | InstructionKind::ListReserve { .. }
        | InstructionKind::ListTryReserve { .. }
        | InstructionKind::ListShrink { .. }
        | InstructionKind::ListPop { .. }
        | InstructionKind::ListRemove { .. }
        | InstructionKind::ListInsert { .. }
        | InstructionKind::ListGet { .. }
        | InstructionKind::ListRead { .. }
        | InstructionKind::CollectionSearch { .. }
        | InstructionKind::ListLen { .. }
        | InstructionKind::ListCapacity { .. } => {
            lists::compile(&mut ctx, instruction, output, loop_latch)
        }

        InstructionKind::ArrayNew { .. }
        | InstructionKind::StructNew { .. }
        | InstructionKind::EnumNew { .. }
        | InstructionKind::Extract { .. }
        | InstructionKind::EnumTag { .. }
        | InstructionKind::VariantExtract { .. }
        | InstructionKind::FieldAddr { .. }
        | InstructionKind::VariantAddr { .. }
        | InstructionKind::ElementAddr { .. }
        | InstructionKind::Borrow { .. }
        | InstructionKind::ClosureNew { .. }
        | InstructionKind::ClosureOwned { .. }
        | InstructionKind::Load { .. }
        | InstructionKind::ReplaceStringField { .. }
        | InstructionKind::SwapPlaces { .. }
        | InstructionKind::Store { .. }
        | InstructionKind::Assign { .. } => {
            places::compile(&mut ctx, instruction, output, redundant_index_check)
        }

        InstructionKind::Call { .. } => calls::compile(&mut ctx, instruction, output),
    }
}
