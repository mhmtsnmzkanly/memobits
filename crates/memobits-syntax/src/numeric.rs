//! Shared integer semantics for static evaluation.
//!
//! Constant items (`memobits-resolve`) and the static-expression checks
//! (`memobits-analysis`) both evaluate integer operators and methods here, so
//! they cannot drift from each other. Values are carried as `i128`; every
//! function takes operands already in range for `kind` and matches the Rust
//! standard-library method of the same name.

use crate::{Expr, ExprKind};

/// Whether an expression is built only from untyped integer literals and
/// arithmetic, bitwise or shift operators. With no other type information such
/// a bitwise or shift expression defaults to `u32` (the hashing convention),
/// while arithmetic literals default to `i32`.
pub fn is_literal_tree(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Number(raw) => raw.is_untyped_integer(),
        ExprKind::Unary { operator, operand } => {
            matches!(operator.as_str(), "+" | "-" | "~") && is_literal_tree(operand)
        }
        ExprKind::Binary {
            operator,
            left,
            right,
        } => {
            matches!(
                operator.as_str(),
                "+" | "-" | "*" | "/" | "%" | "&" | "^" | "|" | "<<" | ">>"
            ) && is_literal_tree(left)
                && is_literal_tree(right)
        }
        _ => false,
    }
}

// Keep the public syntax API for existing const evaluation clients.
pub use memobits_core::integer::{
    bit_count, bitwise, checked, checked_abs, checked_neg, checked_pow, complement, rotate,
    saturating, shift, wrapping, wrapping_neg, wrapping_shift, Arith, IntKind,
};

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn public_numeric_functions_keep_their_input_width() {
        let byte = IntKind::from_name("u8").unwrap();
        assert_eq!(bit_count(byte, 1, "leading_zeros"), 7);
        assert_eq!(rotate(byte, 128, 1, true), 1);
    }
}
