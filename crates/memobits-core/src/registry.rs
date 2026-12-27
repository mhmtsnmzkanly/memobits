//! Integer methods keyed by source spelling. Only Core knows these spellings.
use crate::wrapping::Wrapping;
use crate::{bit_count::Count, integer, Action, CoreOperation, IntKind, Scalar};
use integer::Arith;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Overflow {
    Add,
    Sub,
    Mul,
    Neg,
}

/// Operations whose overflow can be reported or saturated.
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Math {
    Add,
    Sub,
    Mul,
}

impl Math {
    pub fn arithmetic(self) -> Arith {
        match self {
            Self::Add => Arith::Add,
            Self::Sub => Arith::Sub,
            Self::Mul => Arith::Mul,
        }
    }
}

/// Checked negation lowers to subtraction from zero.
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CheckedOp {
    Math(Math),
    Div,
    Rem,
    Shl,
    Shr,
}

impl CheckedOp {
    pub fn parameter(self) -> Scalar {
        match self {
            Self::Shl | Self::Shr => Scalar::U32,
            _ => Scalar::Receiver,
        }
    }
}

/// Operations requiring backend scratch space, traps or aggregate results
/// keep their dedicated lowering paths. Inline operations carry their own
/// identity through IR and emit without backend-specific state.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Method {
    Inline(CoreOperation),
    Absolute,
    Power,
    Saturating(Math),
    Checked(CheckedOp),
    CheckedNeg,
    Overflowing(Overflow),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Output {
    Scalar(Scalar),
    OptionalReceiver,
    ReceiverWithOverflow,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Signature {
    /// The current registry supports read-only scalar operations.
    pub requires_allocation: bool,
    pub signed_only: bool,
    pub parameter: Option<Scalar>,
    pub result: Output,
}

impl Signature {
    pub fn arity(self) -> usize {
        usize::from(self.parameter.is_some())
    }
}

pub struct CoreRegistry;

use Method::*;
impl CoreRegistry {
    pub const METHODS: &'static [(&'static str, Method)] = &[
        ("bit_and", Inline(CoreOperation::BIT_AND)),
        ("bit_or", Inline(CoreOperation::BIT_OR)),
        ("bit_xor", Inline(CoreOperation::BIT_XOR)),
        (
            "count_ones",
            Inline(CoreOperation(Action::Count(Count::Ones))),
        ),
        (
            "count_zeros",
            Inline(CoreOperation(Action::Count(Count::Zeros))),
        ),
        (
            "leading_ones",
            Inline(CoreOperation(Action::Count(Count::LeadingOnes))),
        ),
        (
            "leading_zeros",
            Inline(CoreOperation(Action::Count(Count::LeadingZeros))),
        ),
        (
            "trailing_ones",
            Inline(CoreOperation(Action::Count(Count::TrailingOnes))),
        ),
        (
            "trailing_zeros",
            Inline(CoreOperation(Action::Count(Count::TrailingZeros))),
        ),
        (
            "rotate_left",
            Inline(CoreOperation(Action::Rotate { left: true })),
        ),
        (
            "rotate_right",
            Inline(CoreOperation(Action::Rotate { left: false })),
        ),
        ("abs", Absolute),
        ("pow", Power),
        ("wrapping_add", Inline(CoreOperation::WRAPPING_ADD)),
        ("wrapping_sub", Inline(CoreOperation::WRAPPING_SUB)),
        ("wrapping_mul", Inline(CoreOperation::WRAPPING_MUL)),
        (
            "wrapping_neg",
            Inline(CoreOperation(Action::Wrapping(Wrapping::Neg))),
        ),
        (
            "wrapping_shl",
            Inline(CoreOperation(Action::Wrapping(Wrapping::Shl))),
        ),
        (
            "wrapping_shr",
            Inline(CoreOperation(Action::Wrapping(Wrapping::Shr))),
        ),
        ("saturating_add", Saturating(Math::Add)),
        ("saturating_sub", Saturating(Math::Sub)),
        ("saturating_mul", Saturating(Math::Mul)),
        ("checked_add", Checked(CheckedOp::Math(Math::Add))),
        ("checked_sub", Checked(CheckedOp::Math(Math::Sub))),
        ("checked_mul", Checked(CheckedOp::Math(Math::Mul))),
        ("checked_div", Checked(CheckedOp::Div)),
        ("checked_rem", Checked(CheckedOp::Rem)),
        ("checked_neg", CheckedNeg),
        ("checked_shl", Checked(CheckedOp::Shl)),
        ("checked_shr", Checked(CheckedOp::Shr)),
        ("overflowing_add", Overflowing(Overflow::Add)),
        ("overflowing_sub", Overflowing(Overflow::Sub)),
        ("overflowing_mul", Overflowing(Overflow::Mul)),
        ("overflowing_neg", Overflowing(Overflow::Neg)),
    ];
    pub fn resolve(name: &str) -> Option<Method> {
        Self::METHODS
            .iter()
            .find_map(|&(key, method)| (name == key).then_some(method))
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Fold {
    Integer(i128),
    Overflow,
    Unknown,
}

impl Method {
    /// Integer methods read their operands, never allocate and never call a host.
    pub fn signature(self) -> Signature {
        let parameter = match self {
            Inline(op) => op.parameter(),
            Absolute | CheckedNeg | Overflowing(Overflow::Neg) => None,
            Power => Some(Scalar::U32),
            Checked(op) => Some(op.parameter()),
            _ => Some(Scalar::Receiver),
        };
        let result = match self {
            Inline(op) => Output::Scalar(op.result()),
            Checked(_) | CheckedNeg => Output::OptionalReceiver,
            Overflowing(_) => Output::ReceiverWithOverflow,
            _ => Output::Scalar(Scalar::Receiver),
        };
        Signature {
            requires_allocation: false,
            signed_only: self == Absolute,
            parameter,
            result,
        }
    }

    pub fn fold(self, kind: IntKind, value: i128, arg: Option<i128>) -> Fold {
        let sig = self.signature();
        if !matches!(kind.bits, 8 | 16 | 32 | 64)
            || !kind.contains(value)
            || (sig.signed_only && !kind.signed)
        {
            return Fold::Unknown;
        }
        match (sig.parameter, arg) {
            (None, None) => {}
            (Some(Scalar::Receiver), Some(rhs)) if kind.contains(rhs) => {}
            (Some(Scalar::U32), Some(rhs)) if u32::try_from(rhs).is_ok() => {}
            _ => return Fold::Unknown,
        }
        let checked = |v: Option<i128>| v.map(Fold::Integer).unwrap_or(Fold::Overflow);
        Fold::Integer(match (self, arg) {
            (Inline(op), _) => {
                return op
                    .evaluate(kind, value, arg)
                    .map(Fold::Integer)
                    .unwrap_or(Fold::Unknown)
            }
            (Absolute, None) => return checked(integer::checked_abs(kind, value)),
            (Power, Some(n)) => return checked(integer::checked_pow(kind, value, n as u32)),
            (Saturating(op), Some(n)) => integer::saturating(kind, op.arithmetic(), value, n),
            _ => return Fold::Unknown,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn scalar_contracts_fold_and_reject_wrong_arity() {
        let kind = IntKind::from_name("i16").unwrap();
        for &(name, method) in CoreRegistry::METHODS {
            let sig = method.signature();
            assert!(!sig.requires_allocation);
            let arg = sig.parameter.map(|_| 1);
            let wrong = if arg.is_some() { None } else { Some(1) };
            assert_eq!(method.fold(kind, 3, wrong), Fold::Unknown, "{name}");
            let result = method.fold(kind, 3, arg);
            if matches!(sig.result, Output::Scalar(_)) {
                assert!(matches!(result, Fold::Integer(_)), "{name}");
            } else {
                assert_eq!(result, Fold::Unknown, "{name}");
            }
        }
    }

    #[test]
    fn every_name_and_operation_is_unique() {
        for &(name, method) in CoreRegistry::METHODS {
            assert_eq!(CoreRegistry::resolve(name), Some(method));
            assert_eq!(
                CoreRegistry::METHODS
                    .iter()
                    .filter(|&&(n, m)| n == name || m == method)
                    .count(),
                1
            );
        }
        assert_eq!(CoreRegistry::resolve("not_a_method"), None);
    }
}
