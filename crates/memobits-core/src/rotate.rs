use crate::IntKind;
/// `rotate_left` and `rotate_right` with the count reduced modulo the width.
pub(crate) fn evaluate(kind: IntKind, value: i128, count: u32, left: bool) -> i128 {
    let width = kind.bits;
    let shift = count % width;
    let mask = (1u128 << width) - 1;
    let value = (value as u128) & mask;
    let rotated = if shift == 0 {
        value
    } else if left {
        ((value << shift) | (value >> (width - shift))) & mask
    } else {
        ((value >> shift) | (value << (width - shift))) & mask
    };
    if kind.signed && rotated > kind.max() as u128 {
        rotated as i128 - (1i128 << width)
    } else {
        rotated as i128
    }
}

#[cfg(feature = "wasm-encoder")]
use wasm_encoder::{Function as WasmFunction, Instruction as I};
#[cfg(feature = "wasm-encoder")]
pub(crate) fn emit(body: &mut WasmFunction, kind: IntKind, value: u32, count: u32, left: bool) {
    if kind.bits == 64 {
        body.instruction(&I::LocalGet(value));
        body.instruction(&I::LocalGet(count));
        body.instruction(&I::I64ExtendI32U);
        body.instruction(if left { &I::I64Rotl } else { &I::I64Rotr });
        return;
    }
    if kind.bits == 32 {
        body.instruction(&I::LocalGet(value));
        body.instruction(&I::LocalGet(count));
        body.instruction(if left { &I::I32Rotl } else { &I::I32Rotr });
        return;
    }

    let mask = (1u32 << kind.bits) - 1;
    let shift_op = if left { &I::I32Shl } else { &I::I32ShrU };
    let reverse_op = if left { &I::I32ShrU } else { &I::I32Shl };
    body.instruction(&I::LocalGet(value));
    body.instruction(&I::I32Const(mask as i32));
    body.instruction(&I::I32And);
    body.instruction(&I::LocalGet(count));
    body.instruction(&I::I32Const(kind.bits as i32 - 1));
    body.instruction(&I::I32And);
    body.instruction(shift_op);

    body.instruction(&I::LocalGet(value));
    body.instruction(&I::I32Const(mask as i32));
    body.instruction(&I::I32And);
    body.instruction(&I::I32Const(kind.bits as i32));
    body.instruction(&I::LocalGet(count));
    body.instruction(&I::I32Const(kind.bits as i32 - 1));
    body.instruction(&I::I32And);
    body.instruction(&I::I32Sub);
    body.instruction(reverse_op);
    body.instruction(&I::I32Or);
    crate::normalize(body, kind);
}
