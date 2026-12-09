//! Primitive numeric categories used by operator and cast checking.
use super::Ty;

pub(super) fn numeric(ty: &Ty) -> bool {
    matches!(
        ty,
        Ty::Primitive("i8" | "i16" | "i32" | "i64" | "u8" | "u16" | "u32" | "u64" | "f32" | "f64")
    )
}

pub(super) fn integer(ty: &Ty) -> bool {
    matches!(
        ty,
        Ty::Primitive("i8" | "i16" | "i32" | "i64" | "u8" | "u16" | "u32" | "u64")
    )
}

pub(super) fn int_limit(kind: &str) -> Option<u128> {
    match kind {
        "i8" => Some(127),
        "i16" => Some(32767),
        "i32" => Some(2147483647),
        "i64" => Some(9223372036854775807),
        "u8" => Some(255),
        "u16" => Some(65535),
        "u32" => Some(4294967295),
        "u64" => Some(u64::MAX as u128),
        _ => None,
    }
}

pub(super) fn floating(ty: &Ty) -> bool {
    matches!(ty, Ty::Primitive("f32" | "f64"))
}

/// Interface/method mapping for an overloadable operator.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct OperatorInterface {
    pub(super) interface: &'static str,
    pub(super) method: &'static str,
    pub(super) display: &'static str,
}

const fn op_iface(
    interface: &'static str,
    method: &'static str,
    display: &'static str,
) -> OperatorInterface {
    OperatorInterface {
        interface,
        method,
        display,
    }
}

pub(super) fn binary_overload(operator: &str) -> Option<OperatorInterface> {
    Some(match operator {
        "+" => op_iface("Add", "add", "Add"),
        "-" => op_iface("Sub", "sub", "Sub"),
        "*" => op_iface("Mul", "mul", "Mul"),
        "/" => op_iface("Div", "div", "Div"),
        "%" => op_iface("Rem", "rem", "Rem"),
        "&" => op_iface("BitAnd", "bitand", "BitAnd"),
        "^" => op_iface("BitXor", "bitxor", "BitXor"),
        "|" => op_iface("BitOr", "bitor", "BitOr"),
        "<<" => op_iface("Shl", "shl", "Shl"),
        ">>" => op_iface("Shr", "shr", "Shr"),
        _ => return None,
    })
}

pub(super) fn compound_assign_overload(operator: &str) -> Option<OperatorInterface> {
    Some(match operator {
        "+=" => op_iface("AddAssign", "add_assign", "AddAssign"),
        "-=" => op_iface("SubAssign", "sub_assign", "SubAssign"),
        "*=" => op_iface("MulAssign", "mul_assign", "MulAssign"),
        "/=" => op_iface("DivAssign", "div_assign", "DivAssign"),
        "%=" => op_iface("RemAssign", "rem_assign", "RemAssign"),
        "&=" => op_iface("BitAndAssign", "bitand_assign", "BitAndAssign"),
        "|=" => op_iface("BitOrAssign", "bitor_assign", "BitOrAssign"),
        "^=" => op_iface("BitXorAssign", "bitxor_assign", "BitXorAssign"),
        "<<=" => op_iface("ShlAssign", "shl_assign", "ShlAssign"),
        ">>=" => op_iface("ShrAssign", "shr_assign", "ShrAssign"),
        _ => return None,
    })
}

#[allow(dead_code)]
pub(super) fn unary_overload(operator: &str) -> Option<OperatorInterface> {
    match operator {
        "-" => Some(op_iface("Neg", "neg", "Neg")),
        _ => None,
    }
}

#[allow(dead_code)]
pub(super) fn comparison_overload(operator: &str) -> Option<OperatorInterface> {
    Some(match operator {
        "==" => op_iface("PartialEq", "eq", "PartialEq"),
        "!=" => op_iface("PartialEq", "ne", "PartialEq"),
        "<" => op_iface("PartialOrd", "lt", "PartialOrd"),
        "<=" => op_iface("PartialOrd", "le", "PartialOrd"),
        ">" => op_iface("PartialOrd", "gt", "PartialOrd"),
        ">=" => op_iface("PartialOrd", "ge", "PartialOrd"),
        _ => return None,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn operator_registry_maps_all_supported_operators() {
        for op in ["+", "-", "*", "/", "%", "&", "^", "|", "<<", ">>"] {
            assert!(binary_overload(op).is_some(), "missing binary {op}");
        }
        assert!(binary_overload("==").is_none());

        for op in ["+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=", "<<=", ">>="] {
            assert!(
                compound_assign_overload(op).is_some(),
                "missing compound {op}"
            );
        }
        assert!(compound_assign_overload("=").is_none());

        assert_eq!(unary_overload("-").map(|o| o.interface), Some("Neg"));
        assert!(unary_overload("!").is_none());

        assert_eq!(
            comparison_overload("<=").map(|o| (o.interface, o.method)),
            Some(("PartialOrd", "le"))
        );
        assert_eq!(
            comparison_overload("==").map(|o| (o.interface, o.method)),
            Some(("PartialEq", "eq"))
        );
        assert!(comparison_overload("+").is_none());
    }
}
