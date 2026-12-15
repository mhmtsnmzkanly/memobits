//! Byte- and scalar-level string helpers: boundary and range tests,
//! byte reads and UTF-8 scalar decoding.
use super::*;

pub(crate) fn emit_string_boundary_test(
    body: &mut WasmFunction,
    function: &Function,
    param_count: u32,
    source: &Operand,
    offset: &Operand,
    output: u32,
    layout: &FrameLayout,
    frame: FrameState,
) -> Result<(), String> {
    emit_operand(body, function, param_count, source, layout, Some(frame))?;
    string_descriptor::load_length(body);
    body.instruction(&WasmInstruction::LocalSet(output));
    emit_operand(body, function, param_count, offset, layout, Some(frame))?;
    body.instruction(&WasmInstruction::LocalGet(output));
    body.instruction(&WasmInstruction::I32LeU);
    body.instruction(&WasmInstruction::If(BlockType::Result(ValType::I32)));
    emit_operand(body, function, param_count, offset, layout, Some(frame))?;
    body.instruction(&WasmInstruction::LocalGet(output));
    body.instruction(&WasmInstruction::I32Eq);
    body.instruction(&WasmInstruction::If(BlockType::Result(ValType::I32)));
    body.instruction(&WasmInstruction::I32Const(1));
    body.instruction(&WasmInstruction::Else);
    emit_string_byte(
        body,
        function,
        param_count,
        source,
        offset,
        layout,
        Some(frame),
    )?;
    body.instruction(&WasmInstruction::I32Const(0xc0));
    body.instruction(&WasmInstruction::I32And);
    body.instruction(&WasmInstruction::I32Const(0x80));
    body.instruction(&WasmInstruction::I32Ne);
    body.instruction(&WasmInstruction::End);
    body.instruction(&WasmInstruction::Else);
    body.instruction(&WasmInstruction::I32Const(0));
    body.instruction(&WasmInstruction::End);
    Ok(())
}

pub(crate) fn emit_string_range_test(
    body: &mut WasmFunction,
    function: &Function,
    param_count: u32,
    source: &Operand,
    start: &Operand,
    end: &Operand,
    output: u32,
    layout: &FrameLayout,
    frame: FrameState,
) -> Result<(), String> {
    emit_operand(body, function, param_count, start, layout, Some(frame))?;
    emit_operand(body, function, param_count, end, layout, Some(frame))?;
    body.instruction(&WasmInstruction::I32LeU);
    emit_operand(body, function, param_count, end, layout, Some(frame))?;
    emit_operand(body, function, param_count, source, layout, Some(frame))?;
    string_descriptor::load_length(body);
    body.instruction(&WasmInstruction::I32LeU);
    body.instruction(&WasmInstruction::I32And);
    emit_string_boundary_test(
        body,
        function,
        param_count,
        source,
        start,
        output,
        layout,
        frame,
    )?;
    body.instruction(&WasmInstruction::I32And);
    emit_string_boundary_test(
        body,
        function,
        param_count,
        source,
        end,
        output,
        layout,
        frame,
    )?;
    body.instruction(&WasmInstruction::I32And);
    Ok(())
}

// Call only inside the branch where offset is below the descriptor length.
pub(crate) fn emit_string_byte(
    body: &mut WasmFunction,
    function: &Function,
    param_count: u32,
    source: &Operand,
    offset: &Operand,
    layout: &FrameLayout,
    frame: Option<FrameState>,
) -> Result<(), String> {
    emit_string_byte_address(body, function, param_count, source, offset, layout, frame)?;
    emit_load(body, Primitive::U8);
    Ok(())
}

pub(crate) fn emit_string_byte_at_local(
    body: &mut WasmFunction,
    function: &Function,
    param_count: u32,
    source: &Operand,
    base: u32,
    offset: u32,
    layout: &FrameLayout,
    frame: Option<FrameState>,
) -> Result<(), String> {
    emit_operand(body, function, param_count, source, layout, frame)?;
    string_descriptor::load_address(body);
    if base == u32::MAX {
        body.instruction(&WasmInstruction::I32Const(0));
    } else {
        body.instruction(&WasmInstruction::LocalGet(base));
    }
    body.instruction(&WasmInstruction::LocalGet(offset));
    body.instruction(&WasmInstruction::I32Add);
    body.instruction(&WasmInstruction::I32Add);
    emit_load(body, Primitive::U8);
    Ok(())
}

pub(crate) fn emit_string_byte_address(
    body: &mut WasmFunction,
    function: &Function,
    param_count: u32,
    source: &Operand,
    offset: &Operand,
    layout: &FrameLayout,
    frame: Option<FrameState>,
) -> Result<(), String> {
    emit_operand(body, function, param_count, source, layout, frame)?;
    string_descriptor::load_address(body);
    emit_operand(body, function, param_count, offset, layout, frame)?;
    body.instruction(&WasmInstruction::I32Add);
    Ok(())
}

// Called only after index < len. Return -1 for a continuation byte or a
// width that would run past the logical end.
#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_string_scalar(
    body: &mut WasmFunction,
    function: &Function,
    param_count: u32,
    source: &Operand,
    offset: &Operand,
    layout: &FrameLayout,
    frame: Option<FrameState>,
    lead: u32,
) -> Result<(), String> {
    emit_string_byte(body, function, param_count, source, offset, layout, frame)?;
    body.instruction(&WasmInstruction::LocalSet(lead));
    // UTF-8 is already validated. Prefix ranges select the scalar width.
    // The 0x80..0xbf range is a continuation byte, never a scalar start.
    let prefixes = [
        (0x80, 1, 0x7f),
        (0xc0, 0, 0),
        (0xe0, 2, 0x1f),
        (0xf0, 3, 0x0f),
        (0xf5, 4, 0x07),
    ];
    for (limit, width, mask) in prefixes {
        body.instruction(&WasmInstruction::LocalGet(lead));
        body.instruction(&WasmInstruction::I32Const(limit));
        body.instruction(&WasmInstruction::I32LtU);
        body.instruction(&WasmInstruction::If(BlockType::Result(ValType::I32)));
        match width {
            0 => {
                body.instruction(&WasmInstruction::I32Const(-1));
            }
            1 => {
                body.instruction(&WasmInstruction::LocalGet(lead));
            }
            _ => {
                // index < len ensures subtraction cannot wrap. Checking the
                // remaining width before any tail load bounds all byte offsets.
                emit_operand(body, function, param_count, source, layout, frame)?;
                string_descriptor::load_length(body);
                emit_operand(body, function, param_count, offset, layout, frame)?;
                body.instruction(&WasmInstruction::I32Sub);
                body.instruction(&WasmInstruction::I32Const(width));
                body.instruction(&WasmInstruction::I32GeU);
                body.instruction(&WasmInstruction::If(BlockType::Result(ValType::I32)));
                body.instruction(&WasmInstruction::LocalGet(lead));
                body.instruction(&WasmInstruction::I32Const(mask));
                body.instruction(&WasmInstruction::I32And);
                for delta in 1..width {
                    body.instruction(&WasmInstruction::I32Const(6));
                    body.instruction(&WasmInstruction::I32Shl);
                    emit_string_byte_address(
                        body,
                        function,
                        param_count,
                        source,
                        offset,
                        layout,
                        frame,
                    )?;
                    body.instruction(&WasmInstruction::I32Load8U(MemArg {
                        offset: delta as u64,
                        ..memory_arg(Primitive::U8)
                    }));
                    body.instruction(&WasmInstruction::I32Const(0x3f));
                    body.instruction(&WasmInstruction::I32And);
                    body.instruction(&WasmInstruction::I32Or);
                }
                body.instruction(&WasmInstruction::Else);
                body.instruction(&WasmInstruction::I32Const(-1));
                body.instruction(&WasmInstruction::End);
            }
        }
        body.instruction(&WasmInstruction::Else);
    }
    body.instruction(&WasmInstruction::I32Const(-1));
    for _ in prefixes {
        body.instruction(&WasmInstruction::End);
    }
    Ok(())
}
