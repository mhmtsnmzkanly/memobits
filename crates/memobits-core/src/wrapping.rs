use crate::{integer, IntKind, Scalar};

#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum Wrapping {
    Add,
    Sub,
    Mul,
    Neg,
    Shl,
    Shr,
}

impl Wrapping {
    pub fn parameter(self) -> Option<Scalar> {
        match self {
            Self::Neg => None,
            Self::Shl | Self::Shr => Some(Scalar::U32),
            Self::Add | Self::Sub | Self::Mul => Some(Scalar::Receiver),
        }
    }
    pub fn evaluate(self, kind: IntKind, value: i128, arg: Option<i128>) -> Option<i128> {
        use integer::Arith;
        Some(match self {
            Self::Neg => integer::wrapping_neg(kind, value),
            Self::Shl | Self::Shr => {
                integer::wrapping_shift(kind, self == Self::Shl, value, arg? as u128)
            }
            Self::Add => integer::wrapping(kind, Arith::Add, value, arg?),
            Self::Sub => integer::wrapping(kind, Arith::Sub, value, arg?),
            Self::Mul => integer::wrapping(kind, Arith::Mul, value, arg?),
        })
    }
}

#[cfg(feature = "wasm-encoder")]
use crate::normalize;
#[cfg(feature = "wasm-encoder")]
use wasm_encoder::{Function as WasmFunction, Instruction as I};

#[cfg(feature = "wasm-encoder")]
impl Wrapping {
    pub fn emit(
        self,
        body: &mut WasmFunction,
        kind: IntKind,
        value: u32,
        arg: Option<u32>,
    ) -> Result<(), String> {
        let wide = kind.bits == 64;
        match (self, arg) {
            (Self::Shl | Self::Shr, Some(n)) => {
                emit_shift(body, self == Self::Shl, kind, value, n, true);
                return Ok(());
            }
            (Self::Neg, None) => {
                body.instruction(if wide {
                    &I::I64Const(0)
                } else {
                    &I::I32Const(0)
                });
                body.instruction(&I::LocalGet(value));
                body.instruction(if wide { &I::I64Sub } else { &I::I32Sub });
            }
            (op, Some(rhs)) => {
                let ins = match (op, wide) {
                    (Self::Add, false) => I::I32Add,
                    (Self::Add, true) => I::I64Add,
                    (Self::Sub, false) => I::I32Sub,
                    (Self::Sub, true) => I::I64Sub,
                    (Self::Mul, false) => I::I32Mul,
                    (Self::Mul, true) => I::I64Mul,
                    _ => return Err("invalid wrapping operation".into()),
                };
                body.instruction(&I::LocalGet(value));
                body.instruction(&I::LocalGet(rhs));
                body.instruction(&ins);
            }
            _ => return Err("missing wrapping operand".into()),
        }
        normalize(body, kind);
        Ok(())
    }
}

/// A strict caller must check the shift count before requesting an unmasked shift.
#[cfg(feature = "wasm-encoder")]
pub fn emit_shift(
    body: &mut WasmFunction,
    left_shift: bool,
    kind: IntKind,
    left: u32,
    count: u32,
    masked: bool,
) {
    body.instruction(&I::LocalGet(left));
    body.instruction(&I::LocalGet(count));
    if masked {
        body.instruction(&I::I32Const(kind.bits as i32 - 1));
        body.instruction(&I::I32And);
    }
    if kind.bits == 64 {
        body.instruction(&I::I64ExtendI32U);
        body.instruction(match (left_shift, kind.signed) {
            (true, _) => &I::I64Shl,
            (false, true) => &I::I64ShrS,
            (false, false) => &I::I64ShrU,
        });
    } else {
        body.instruction(match (left_shift, kind.signed) {
            (true, _) => &I::I32Shl,
            (false, true) => &I::I32ShrS,
            (false, false) => &I::I32ShrU,
        });
        if left_shift {
            normalize(body, kind);
        }
    }
}
