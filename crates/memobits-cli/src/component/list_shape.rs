//! Canonical List shape traversal shared by the component adapters: nesting
//! depth, leaf type, supported leaves and the `(depth, width, strings)`
//! triple passed to the recursive List helpers.

use memobits_ir::{Primitive, Type};

use super::abi_helpers::primitive_layout;

/// Primitives a canonical List may carry (everything except Unit).
pub(super) fn primitive_supported(ty: &Type) -> bool {
    matches!(
        ty,
        Type::Primitive(
            Primitive::Bool
                | Primitive::Char
                | Primitive::I8
                | Primitive::I16
                | Primitive::I32
                | Primitive::I64
                | Primitive::U8
                | Primitive::U16
                | Primitive::U32
                | Primitive::U64
                | Primitive::F32
                | Primitive::F64
        )
    )
}

/// A supported primitive or String, possibly wrapped in nested Lists.
pub(super) fn is_supported_element(ty: &Type) -> bool {
    *ty == Type::String
        || primitive_supported(ty)
        || matches!(ty, Type::List(element) if is_supported_element(element))
}

/// Number of directly nested `List` wrappers.
pub(super) fn list_depth(ty: &Type) -> usize {
    let mut depth = 0;
    let mut current = ty;
    while let Type::List(element) = current {
        depth += 1;
        current = element;
    }
    depth
}

/// The innermost non-List type.
pub(super) fn list_leaf(ty: &Type) -> &Type {
    let mut current = ty;
    while let Type::List(element) = current {
        current = element;
    }
    current
}

pub(super) fn is_string_list(ty: &Type) -> bool {
    matches!(ty, Type::List(element) if **element == Type::String)
}

/// `(depth, leaf width, 1 if the leaf is String)` for a validated List.
pub(super) fn list_shape(ty: &Type) -> (i32, i32, i32) {
    let leaf = list_leaf(ty);
    let width = match leaf {
        Type::Primitive(primitive) => primitive_layout(*primitive).0 as i32,
        Type::String => 0,
        _ => unreachable!("supported Lists have primitive or String leaves"),
    };
    (
        list_depth(ty) as i32,
        width,
        i32::from(*leaf == Type::String),
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    fn list(ty: Type) -> Type {
        Type::List(Box::new(ty))
    }

    #[test]
    fn list_shape_reports_depth_width_and_string_leaves() {
        let bytes = list(list(Type::Primitive(Primitive::U16)));
        assert_eq!(list_depth(&bytes), 2);
        assert_eq!(list_leaf(&bytes), &Type::Primitive(Primitive::U16));
        assert_eq!(list_shape(&bytes), (2, 2, 0));
        let strings = list(list(list(Type::String)));
        assert_eq!(list_shape(&strings), (3, 0, 1));
        assert!(is_string_list(&list(Type::String)));
        assert!(!is_string_list(&strings));
        assert!(is_supported_element(&strings));
        assert!(!is_supported_element(&list(Type::Primitive(
            Primitive::Unit
        ))));
    }
}
