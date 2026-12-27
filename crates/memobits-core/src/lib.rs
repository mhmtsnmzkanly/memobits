//! Compiler-owned operations. No parser, IR or runtime dependency.
#[cfg(feature = "wasm-encoder")]
pub mod arithmetic;
mod bit_count;
#[cfg(feature = "wasm-encoder")]
mod descriptor;
pub mod float;
pub mod host;
pub mod integer;
pub mod intrinsics;
pub mod library;
#[cfg(feature = "wasm-encoder")]
pub mod list_descriptor;
#[cfg(feature = "wasm-encoder")]
pub mod overflow;
#[cfg(feature = "wasm-encoder")]
pub mod power;
mod registry;
mod rotate;
pub mod string;
#[cfg(feature = "wasm-encoder")]
pub mod string_descriptor;
mod wrapping;
use bit_count::Count;
#[cfg(feature = "wasm-encoder")]
pub use integer::normalize;
pub use integer::IntKind;
pub use registry::{CheckedOp, CoreRegistry, Fold, Math, Method, Output, Overflow, Signature};
#[cfg(feature = "wasm-encoder")]
pub use wrapping::emit_shift;
use wrapping::Wrapping;

/// Relative type used by the integer-method signature.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Scalar {
    Receiver,
    U32,
}

/// All operations registered here read an integer by value, have no host
/// dependencies, allocate no guest memory and produce one scalar.
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct CoreOperation(Action);

#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
enum Action {
    Count(Count),
    Wrapping(Wrapping),
    Bitwise(Bitwise),
    Rotate { left: bool },
}

#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
enum Bitwise {
    And,
    Or,
    Xor,
}

impl Bitwise {
    fn symbol(self) -> char {
        match self {
            Self::And => '&',
            Self::Or => '|',
            Self::Xor => '^',
        }
    }
    #[cfg(feature = "wasm-encoder")]
    fn emit(self, body: &mut wasm_encoder::Function, wide: bool, left: u32, right: u32) {
        use wasm_encoder::Instruction as I;
        body.instruction(&I::LocalGet(left));
        body.instruction(&I::LocalGet(right));
        body.instruction(match (self, wide) {
            (Self::And, false) => &I::I32And,
            (Self::And, true) => &I::I64And,
            (Self::Or, false) => &I::I32Or,
            (Self::Or, true) => &I::I64Or,
            (Self::Xor, false) => &I::I32Xor,
            (Self::Xor, true) => &I::I64Xor,
        });
    }
}

#[cfg(feature = "wasm-encoder")]
pub struct EmitContext<'a> {
    pub body: &'a mut wasm_encoder::Function,
    pub kind: IntKind,
    pub receiver: u32,
    pub argument: Option<u32>,
}

impl CoreOperation {
    pub const WRAPPING_ADD: Self = Self(Action::Wrapping(Wrapping::Add));
    pub const WRAPPING_SUB: Self = Self(Action::Wrapping(Wrapping::Sub));
    pub const WRAPPING_MUL: Self = Self(Action::Wrapping(Wrapping::Mul));
    pub const BIT_AND: Self = Self(Action::Bitwise(Bitwise::And));
    pub const BIT_OR: Self = Self(Action::Bitwise(Bitwise::Or));
    pub const BIT_XOR: Self = Self(Action::Bitwise(Bitwise::Xor));

    pub fn parameter(self) -> Option<Scalar> {
        match self.0 {
            Action::Wrapping(op) => op.parameter(),
            Action::Count(_) => None,
            Action::Bitwise(_) => Some(Scalar::Receiver),
            Action::Rotate { .. } => Some(Scalar::U32),
        }
    }
    pub fn result(self) -> Scalar {
        match self.0 {
            Action::Count(_) => Scalar::U32,
            Action::Wrapping(_) | Action::Bitwise(_) | Action::Rotate { .. } => Scalar::Receiver,
        }
    }
    pub fn arity(self) -> usize {
        usize::from(self.parameter().is_some())
    }

    fn evaluate(self, kind: IntKind, value: i128, argument: Option<i128>) -> Option<i128> {
        if !matches!(kind.bits, 8 | 16 | 32 | 64) || !kind.contains(value) {
            return None;
        }
        match (self.0, argument) {
            (Action::Wrapping(op), arg) => op.evaluate(kind, value, arg),
            (Action::Bitwise(op), Some(rhs)) if kind.contains(rhs) => {
                Some(integer::bitwise(op.symbol(), value, rhs))
            }
            (Action::Count(count), None) => {
                Some(bit_count::evaluate(count, kind.bits, value).into())
            }
            (Action::Rotate { left }, Some(n)) => {
                Some(rotate::evaluate(kind, value, n.try_into().ok()?, left))
            }
            _ => None,
        }
    }

    #[cfg(feature = "wasm-encoder")]
    pub fn emit(self, ctx: EmitContext<'_>) -> Result<(), String> {
        let EmitContext {
            body,
            kind,
            receiver,
            argument,
        } = ctx;
        if !matches!(kind.bits, 8 | 16 | 32 | 64) {
            return Err("unsupported Core integer width".into());
        }
        match (self.0, argument) {
            (Action::Wrapping(op), arg) => op.emit(body, kind, receiver, arg),
            (Action::Bitwise(op), Some(rhs)) => {
                op.emit(body, kind.bits == 64, receiver, rhs);
                Ok(())
            }
            (Action::Count(count), None) => bit_count::emit(body, count, receiver, kind.bits),
            (Action::Rotate { left }, Some(n)) => {
                rotate::emit(body, kind, receiver, n, left);
                Ok(())
            }
            _ => Err("invalid Core operation arity".into()),
        }
    }
}
