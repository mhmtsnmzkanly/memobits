//! Wasm lowering for bitwise, shift, wrapping, saturating, checked, overflowing
//! and power integer operations at every width.
//!
//! Narrow integers (8, 16 and 32 bits) live in `i32` locals, normalized: signed
//! values are sign-extended and unsigned values zero-extended. 64-bit integers
//! live in `i64` locals. Every result is normalized again for the source width.
use super::{
    emit_address, emit_store, scalar_option_offsets, trap_if, FrameLayout, FrameState, Site,
    TrapReason,
};
use memobits_ir::{BinaryOp, Function, Primitive, ValueId};
use wasm_encoder::{Function as WasmFunction, Instruction as I};

use memobits_core::{overflow, power, Math};

/// Push the bitwise complement of the integer in local `input`. Signed narrow
/// values stay sign-extended under `xor -1`; unsigned ones are masked.
pub(super) fn emit_complement(
    body: &mut WasmFunction,
    input: u32,
    primitive: Primitive,
) -> Result<(), String> {
    let kind = primitive.integer_kind().ok_or("expected an integer")?;
    body.instruction(&I::LocalGet(input));
    if kind.wide() {
        body.instruction(&I::I64Const(-1));
        body.instruction(&I::I64Xor);
    } else {
        body.instruction(&I::I32Const(-1));
        body.instruction(&I::I32Xor);
        memobits_core::normalize(body, kind);
    }
    Ok(())
}

/// Whether this module lowers the operation (every width).
pub(super) fn handles(op: BinaryOp) -> bool {
    matches!(
        op,
        BinaryOp::Saturating(_)
            | BinaryOp::MultiplyOverflowed
            | BinaryOp::Power
            | BinaryOp::Core(_)
            | BinaryOp::ShiftLeft
            | BinaryOp::ShiftRight
    )
}

pub(super) fn is_checked(op: BinaryOp) -> bool {
    matches!(op, BinaryOp::Checked(_))
}

/// Non-checked operations: the result is stored in `output`.
#[allow(clippy::too_many_arguments)]
pub(super) fn emit(
    body: &mut WasmFunction,
    op: BinaryOp,
    left: u32,
    right: u32,
    primitive: Primitive,
    output: u32,
    scratch: u32,
    power_count: u32,
    site: Site,
) -> Result<(), String> {
    let kind = primitive.integer_kind().ok_or("expected an integer")?;
    match op {
        BinaryOp::MultiplyOverflowed => {
            overflow::emit_arith_flag(body, Math::Mul, kind, left, right, scratch);
        }
        BinaryOp::Power => power::emit(
            memobits_core::EmitContext {
                body,
                kind,
                receiver: left,
                argument: Some(right),
            },
            output,
            scratch,
            power_count,
            &mut |body| trap_if(body, site, TrapReason::Multiply),
        )?,
        BinaryOp::Core(operation) => operation.emit(memobits_core::EmitContext {
            body,
            kind,
            receiver: left,
            argument: Some(right),
        })?,
        BinaryOp::ShiftLeft | BinaryOp::ShiftRight => {
            body.instruction(&I::LocalGet(right));
            body.instruction(&I::I32Const(kind.bits as i32));
            body.instruction(&I::I32GeU);
            trap_if(body, site, TrapReason::ShiftCount);
            memobits_core::emit_shift(body, op == BinaryOp::ShiftLeft, kind, left, right, false);
        }
        BinaryOp::Saturating(op) => overflow::emit_saturating(body, op, kind, left, right, scratch),
        _ => return Err("unsupported integer operation".into()),
    }
    if op != BinaryOp::Power {
        body.instruction(&I::LocalSet(output));
    }
    Ok(())
}

/// Checked operations: build the scalar option `T?` in the frame cell of the
/// output value. `flag_local` is an `i32` scratch (the output's own local).
#[allow(clippy::too_many_arguments)]
pub(super) fn emit_checked(
    body: &mut WasmFunction,
    op: BinaryOp,
    left: u32,
    right: u32,
    primitive: Primitive,
    flag_local: u32,
    scratch: u32,
    function: &Function,
    value: ValueId,
    layout: &FrameLayout,
    frame: Option<FrameState>,
) -> Result<(), String> {
    let kind = primitive.integer_kind().ok_or("expected an integer")?;
    let frame = frame.ok_or("checked integer operation requires a frame")?;
    let (tag, payload) = scalar_option_offsets(layout, function, value)?;
    let BinaryOp::Checked(checked) = op else {
        return Err("expected checked integer operation".into());
    };
    overflow::emit_checked(body, checked, kind, left, right, flag_local, scratch);
    // Some = 0 and None = 1, so the overflow flag is the tag.
    emit_address(body, frame, payload);
    memobits_core::arithmetic::push_payload(body, kind, scratch);
    emit_store(body, primitive);
    emit_address(body, frame, tag);
    body.instruction(&I::LocalGet(flag_local));
    emit_store(body, Primitive::U8);
    Ok(())
}
