//! Integer overflow flags and payloads, independent of guest frame layout.
use crate::{CheckedOp, IntKind as Kind, Math as Arith};
use wasm_encoder::{BlockType, Function as WasmFunction, Instruction as I};
/// Compute `left op right` into the i64 `scratch` (the exact result for narrow
/// types, the wrapped result for 64-bit types) and push an `i32` overflow flag.
pub fn emit_arith_flag(
    body: &mut WasmFunction,
    op: Arith,
    kind: Kind,
    left: u32,
    right: u32,
    scratch: u32,
) {
    let get = |body: &mut WasmFunction, local: u32| {
        body.instruction(&I::LocalGet(local));
    };
    if !kind.wide() {
        for local in [left, right] {
            get(body, local);
            body.instruction(if kind.signed {
                &I::I64ExtendI32S
            } else {
                &I::I64ExtendI32U
            });
        }
        body.instruction(match op {
            Arith::Add => &I::I64Add,
            Arith::Sub => &I::I64Sub,
            Arith::Mul => &I::I64Mul,
        });
        body.instruction(&I::LocalSet(scratch));
        if kind.signed {
            get(body, scratch);
            body.instruction(&I::I64Const(kind.min() as i64));
            body.instruction(&I::I64LtS);
            get(body, scratch);
            body.instruction(&I::I64Const(kind.max() as i64));
            body.instruction(&I::I64GtS);
            body.instruction(&I::I32Or);
        } else {
            get(body, scratch);
            body.instruction(&I::I64Const(kind.max() as i64));
            body.instruction(&I::I64GtU);
        }
        return;
    }
    get(body, left);
    get(body, right);
    body.instruction(match op {
        Arith::Add => &I::I64Add,
        Arith::Sub => &I::I64Sub,
        Arith::Mul => &I::I64Mul,
    });
    body.instruction(&I::LocalSet(scratch));
    match (op, kind.signed) {
        (Arith::Add, true) => {
            // Overflow when both operands differ in sign from the result.
            for local in [left, right] {
                get(body, local);
                get(body, scratch);
                body.instruction(&I::I64Xor);
            }
            body.instruction(&I::I64And);
            body.instruction(&I::I64Const(0));
            body.instruction(&I::I64LtS);
        }
        (Arith::Add, false) => {
            get(body, scratch);
            get(body, left);
            body.instruction(&I::I64LtU);
        }
        (Arith::Sub, true) => {
            get(body, left);
            get(body, right);
            body.instruction(&I::I64Xor);
            get(body, left);
            get(body, scratch);
            body.instruction(&I::I64Xor);
            body.instruction(&I::I64And);
            body.instruction(&I::I64Const(0));
            body.instruction(&I::I64LtS);
        }
        (Arith::Sub, false) => {
            get(body, left);
            get(body, right);
            body.instruction(&I::I64LtU);
        }
        (Arith::Mul, signed) => {
            // The quotient check below can itself trap for MIN / -1, so that
            // pair (in either order) is reported as overflow first.
            let inner = |body: &mut WasmFunction| {
                get(body, left);
                body.instruction(&I::I64Eqz);
                body.instruction(&I::If(BlockType::Result(wasm_encoder::ValType::I32)));
                body.instruction(&I::I32Const(0));
                body.instruction(&I::Else);
                get(body, scratch);
                get(body, left);
                body.instruction(if signed { &I::I64DivS } else { &I::I64DivU });
                get(body, right);
                body.instruction(&I::I64Ne);
                body.instruction(&I::End);
            };
            if signed {
                for (index, (a, b)) in [(left, right), (right, left)].into_iter().enumerate() {
                    get(body, a);
                    body.instruction(&I::I64Const(i64::MIN));
                    body.instruction(&I::I64Eq);
                    get(body, b);
                    body.instruction(&I::I64Const(-1));
                    body.instruction(&I::I64Eq);
                    body.instruction(&I::I32And);
                    if index == 1 {
                        body.instruction(&I::I32Or);
                    }
                }
                body.instruction(&I::If(BlockType::Result(wasm_encoder::ValType::I32)));
                body.instruction(&I::I32Const(1));
                body.instruction(&I::Else);
                inner(body);
                body.instruction(&I::End);
            } else {
                inner(body);
            }
        }
    }
}

pub fn emit_saturating(
    body: &mut WasmFunction,
    arith: Arith,
    kind: Kind,
    left: u32,
    right: u32,
    scratch: u32,
) {
    emit_arith_flag(body, arith, kind, left, right, scratch);
    if kind.wide() {
        // Saturated value when the flag is set.
        body.instruction(&I::If(BlockType::Result(wasm_encoder::ValType::I64)));
        if !kind.signed {
            body.instruction(&I::I64Const(if arith == Arith::Sub { 0 } else { -1 }));
        } else {
            body.instruction(&I::I64Const(i64::MIN));
            body.instruction(&I::I64Const(i64::MAX));
            match arith {
                Arith::Add => {
                    // Negative addend: underflow to MIN.
                    body.instruction(&I::LocalGet(right));
                }
                Arith::Sub => {
                    // Negative subtrahend: overflow to MAX, so pick MIN
                    // for the opposite condition.
                    body.instruction(&I::LocalGet(right));
                    body.instruction(&I::I64Const(0));
                    body.instruction(&I::I64GeS);
                }
                Arith::Mul => {
                    body.instruction(&I::LocalGet(left));
                    body.instruction(&I::LocalGet(right));
                    body.instruction(&I::I64Xor);
                }
            }
            if arith != Arith::Sub {
                body.instruction(&I::I64Const(0));
                body.instruction(&I::I64LtS);
            }
            body.instruction(&I::Select);
        }
        body.instruction(&I::Else);
        body.instruction(&I::LocalGet(scratch));
        body.instruction(&I::End);
    } else {
        // The exact result is in `scratch`: clamp it.
        body.instruction(&I::Drop);
        if kind.signed {
            for (limit, below) in [(kind.min() as i64, true), (kind.max() as i64, false)] {
                body.instruction(&I::I64Const(limit));
                body.instruction(&I::LocalGet(scratch));
                body.instruction(&I::LocalGet(scratch));
                body.instruction(&I::I64Const(limit));
                body.instruction(if below { &I::I64LtS } else { &I::I64GtS });
                body.instruction(&I::Select);
                body.instruction(&I::LocalSet(scratch));
            }
        } else {
            // A negative exact result looks huge when compared unsigned.
            body.instruction(&I::I64Const(if arith == Arith::Sub {
                0
            } else {
                kind.max() as i64
            }));
            body.instruction(&I::LocalGet(scratch));
            body.instruction(&I::LocalGet(scratch));
            body.instruction(&I::I64Const(kind.max() as i64));
            body.instruction(&I::I64GtU);
            body.instruction(&I::Select);
            body.instruction(&I::LocalSet(scratch));
        }
        body.instruction(&I::LocalGet(scratch));
        body.instruction(&I::I32WrapI64);
    }
}
/// Set the failure flag and write a valid result into the scratch local.
/// The calling backend owns the option frame and tag representation.
pub fn emit_checked(
    body: &mut WasmFunction,
    op: CheckedOp,
    kind: Kind,
    left: u32,
    right: u32,
    flag_local: u32,
    scratch: u32,
) {
    match op {
        CheckedOp::Math(arith) => {
            emit_arith_flag(body, arith, kind, left, right, scratch);
            body.instruction(&I::LocalSet(flag_local));
        }
        CheckedOp::Shl | CheckedOp::Shr => {
            body.instruction(&I::LocalGet(right));
            body.instruction(&I::I32Const(kind.bits as i32));
            body.instruction(&I::I32GeU);
            body.instruction(&I::LocalSet(flag_local));
            crate::emit_shift(body, op == CheckedOp::Shl, kind, left, right, true);
            widen_into(body, kind, scratch);
        }
        CheckedOp::Div | CheckedOp::Rem => {
            let divide = op == CheckedOp::Div;
            let (zero, minus_one, min_value) = if kind.wide() {
                (
                    I::I64Const(0),
                    I::I64Const(-1),
                    I::I64Const(kind.min() as i64),
                )
            } else {
                (
                    I::I32Const(0),
                    I::I32Const(-1),
                    I::I32Const(kind.min() as i32),
                )
            };
            let eq = if kind.wide() { I::I64Eq } else { I::I32Eq };
            body.instruction(&I::LocalGet(right));
            body.instruction(&zero);
            body.instruction(&eq);
            if divide && kind.signed {
                body.instruction(&I::LocalGet(left));
                body.instruction(&min_value);
                body.instruction(&eq);
                body.instruction(&I::LocalGet(right));
                body.instruction(&minus_one);
                body.instruction(&eq);
                body.instruction(&I::I32And);
                body.instruction(&I::I32Or);
            }
            body.instruction(&I::LocalSet(flag_local));
            body.instruction(&I::LocalGet(flag_local));
            body.instruction(&I::I32Eqz);
            body.instruction(&I::If(BlockType::Empty));
            body.instruction(&I::LocalGet(left));
            body.instruction(&I::LocalGet(right));
            body.instruction(match (divide, kind.signed, kind.wide()) {
                (true, true, false) => &I::I32DivS,
                (true, false, false) => &I::I32DivU,
                (false, true, false) => &I::I32RemS,
                (false, false, false) => &I::I32RemU,
                (true, true, true) => &I::I64DivS,
                (true, false, true) => &I::I64DivU,
                (false, true, true) => &I::I64RemS,
                (false, false, true) => &I::I64RemU,
            });
            widen_top(body, kind);
            body.instruction(&I::LocalSet(scratch));
            body.instruction(&I::End);
        }
    }
}

/// Extend the `i32` on the stack to `i64` for narrow kinds.
fn widen_top(body: &mut WasmFunction, kind: Kind) {
    if !kind.wide() {
        body.instruction(if kind.signed {
            &I::I64ExtendI32S
        } else {
            &I::I64ExtendI32U
        });
    }
}

fn widen_into(body: &mut WasmFunction, kind: Kind, scratch: u32) {
    widen_top(body, kind);
    body.instruction(&I::LocalSet(scratch));
}
