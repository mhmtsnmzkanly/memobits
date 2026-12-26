//! Canonical semantic type model and its conversion boundary to `memobits-ir`.

use std::rc::Rc;

use memobits_ir::{
    Access as IrAccess, ParameterType, Primitive, Signature, Type as IrType, TypeId,
};
use memobits_syntax::Access;

use super::owned_fn;

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(in crate::types) enum Ty {
    Primitive(&'static str),
    String,
    EmbeddedBytes,
    List(Box<Ty>),
    /// Core `Box<T>`: a single-owner heap box. The IR stores it
    /// as a one-element list, so every list owner rule applies to it.
    Box(Box<Ty>),
    Array(Box<Ty>, u32),
    /// A struct, by index in the type table, with its name for messages.
    Struct(u32, Rc<str>),
    /// A tuple occurrence with recursively scoped aliases. The id remains the
    /// canonical identity of its ordered element types.
    Tuple(u32, Rc<str>, TupleAliases),
    /// An enum, by index in the same table as structs, with its name.
    Enum(u32, Rc<str>),
    Reference {
        access: IrAccess,
        inner: Box<Ty>,
        origin: ReferenceOrigin,
    },
    /// `fn(..) -> R`, or `var fn(..) -> R` when the flag is set: a value whose
    /// environment may change when it is called.
    Function(Vec<FunctionParameter>, Box<Ty>, bool, Option<usize>),
    Never,
    Error,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(in crate::types) struct TupleAliases {
    pub(in crate::types) labels: Vec<Option<String>>,
    pub(in crate::types) nested: Vec<Option<Box<TupleAliases>>>,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(in crate::types) enum ReferenceOrigin {
    Binding(usize),
    Temporary,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(in crate::types) struct FunctionParameter {
    pub(in crate::types) access: IrAccess,
    pub(in crate::types) ty: Ty,
    /// A `share fn` parameter reassigned by its body borrows a writable
    /// caller-owned function cell instead of only sharing its captures.
    pub(in crate::types) reassignable: bool,
}

impl Ty {
    /// Canonical semantic equality: nominal types compare by canonical ID,
    /// tuples ignore scoped label aliases, and references preserve `Access`.
    #[allow(dead_code)]
    pub(in crate::types) fn canonical_eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Primitive(a), Self::Primitive(b)) => a == b,
            (Self::EmbeddedBytes, Self::EmbeddedBytes)
            | (Self::String, Self::String)
            | (Self::Never, Self::Never)
            | (Self::Error, Self::Error) => true,
            (Self::List(a), Self::List(b)) | (Self::Box(a), Self::Box(b)) => a.canonical_eq(b),
            (Self::Array(a, len_a), Self::Array(b, len_b)) => len_a == len_b && a.canonical_eq(b),
            (Self::Struct(a, _), Self::Struct(b, _))
            | (Self::Tuple(a, _, _), Self::Tuple(b, _, _))
            | (Self::Enum(a, _), Self::Enum(b, _)) => a == b,
            (
                Self::Reference {
                    access: access_a,
                    inner: inner_a,
                    ..
                },
                Self::Reference {
                    access: access_b,
                    inner: inner_b,
                    ..
                },
            ) => access_a == access_b && inner_a.canonical_eq(inner_b),
            (
                Self::Function(params_a, res_a, var_a, src_a),
                Self::Function(params_b, res_b, var_b, src_b),
            ) => {
                var_a == var_b
                    && src_a == src_b
                    && res_a.canonical_eq(res_b)
                    && params_a.len() == params_b.len()
                    && params_a.iter().zip(params_b).all(|(a, b)| {
                        a.access == b.access
                            && a.reassignable == b.reassignable
                            && a.ty.canonical_eq(&b.ty)
                    })
            }
            _ => false,
        }
    }
}

pub(in crate::types) fn ir_access(access: Access) -> IrAccess {
    match access {
        Access::Owned => IrAccess::Owned,
        Access::Borrow => IrAccess::Borrow,
        Access::Share => IrAccess::Share,
    }
}

/// The access recorded in IR for a parameter of this type: a `share fn`
/// parameter is a borrow in IR (the function value itself is never written;
/// the share effect lives in the closure's loans on its captures).
pub(in crate::types) fn ir_parameter_access(
    access: IrAccess,
    ty: &IrType,
    reassignable: bool,
) -> IrAccess {
    if access == IrAccess::Share
        && !reassignable
        && (matches!(ty, IrType::Function(_))
            || matches!(ty, IrType::Struct(id) if owned_fn::is_wrapper(id.0)))
    {
        IrAccess::Borrow
    } else {
        access
    }
}

/// Scalar IR signature of a `fn(..) -> R` value: one function index / closure
/// word. Owned function types wrap it in a struct (see `owned_fn`).
pub(in crate::types) fn ir_scalar_function(ty: &Ty) -> Option<IrType> {
    let Ty::Function(parameters, result, _, source) = ty else {
        return None;
    };
    Some(IrType::Function(Signature {
        parameters: parameters
            .iter()
            .map(|p| {
                let ty = ir_type(&p.ty)?;
                Some(ParameterType {
                    access: ir_parameter_access(p.access, &ty, p.reassignable),
                    ty,
                })
            })
            .collect::<Option<Vec<_>>>()?,
        result: Box::new(ir_type(result)?),
        borrowed_result_source: *source,
    }))
}

pub(in crate::types) fn ir_type(ty: &Ty) -> Option<IrType> {
    Some(match ty {
        Ty::Primitive(name) => IrType::Primitive(match *name {
            "Unit" => Primitive::Unit,
            "bool" => Primitive::Bool,
            "char" => Primitive::Char,
            "i8" => Primitive::I8,
            "i16" => Primitive::I16,
            "i32" => Primitive::I32,
            "i64" => Primitive::I64,
            "u8" => Primitive::U8,
            "u16" => Primitive::U16,
            "u32" => Primitive::U32,
            "u64" => Primitive::U64,
            "f32" => Primitive::F32,
            "f64" => Primitive::F64,
            _ => return None,
        }),
        Ty::Function(..) => IrType::Struct(TypeId(owned_fn::wrapper_id(ty)?)),
        Ty::Reference { access, inner, .. } => {
            let inner = ir_type(inner)?;
            IrType::Reference {
                access: ir_parameter_access(*access, &inner, false),
                inner: Box::new(inner),
            }
        }
        Ty::List(element) => IrType::List(Box::new(ir_type(element)?)),
        Ty::Box(element) => IrType::Box(Box::new(ir_type(element)?)),
        Ty::Array(element, len) => IrType::Array {
            element: Box::new(ir_type(element)?),
            len: *len,
        },
        Ty::Struct(id, _) | Ty::Tuple(id, _, _) => IrType::Struct(TypeId(*id)),
        Ty::Enum(id, _) => IrType::Enum(TypeId(*id)),
        Ty::String => IrType::String,
        Ty::EmbeddedBytes => IrType::EmbeddedBytes,
        Ty::Never | Ty::Error => return None,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn canonical_eq_distinguishes_nominal_ids_and_reference_access() {
        let s1 = Ty::Struct(1, Rc::from("Point"));
        let s2 = Ty::Struct(2, Rc::from("Point"));
        assert!(!s1.canonical_eq(&s2));
        assert!(s1.canonical_eq(&Ty::Struct(1, Rc::from("AliasPoint"))));

        let t1 = Ty::Tuple(
            5,
            Rc::from("(i32, bool)"),
            TupleAliases {
                labels: vec![Some("x".into()), None],
                nested: vec![None, None],
            },
        );
        let t2 = Ty::Tuple(
            5,
            Rc::from("(i32, bool)"),
            TupleAliases {
                labels: vec![None, Some("ok".into())],
                nested: vec![None, None],
            },
        );
        assert!(t1.canonical_eq(&t2));

        let borrow_str = Ty::Reference {
            access: IrAccess::Borrow,
            inner: Box::new(Ty::String),
            origin: ReferenceOrigin::Temporary,
        };
        let share_str = Ty::Reference {
            access: IrAccess::Share,
            inner: Box::new(Ty::String),
            origin: ReferenceOrigin::Binding(0),
        };
        assert!(!borrow_str.canonical_eq(&share_str));
    }

    #[test]
    fn ir_type_maps_semantic_types_and_omits_non_ir_sentinels() {
        assert_eq!(
            ir_type(&Ty::Primitive("i32")),
            Some(IrType::Primitive(Primitive::I32))
        );
        assert_eq!(ir_type(&Ty::String), Some(IrType::String));
        assert_eq!(
            ir_type(&Ty::List(Box::new(Ty::Primitive("u8")))),
            Some(IrType::List(Box::new(IrType::Primitive(Primitive::U8))))
        );
        assert_eq!(
            ir_type(&Ty::Box(Box::new(Ty::Primitive("bool")))),
            Some(IrType::Box(Box::new(IrType::Primitive(Primitive::Bool))))
        );
        assert_eq!(
            ir_type(&Ty::Array(Box::new(Ty::Primitive("f64")), 4)),
            Some(IrType::Array {
                element: Box::new(IrType::Primitive(Primitive::F64)),
                len: 4,
            })
        );
        assert_eq!(
            ir_type(&Ty::Enum(3, Rc::from("Choice"))),
            Some(IrType::Enum(TypeId(3)))
        );
        assert_eq!(ir_type(&Ty::Never), None);
        assert_eq!(ir_type(&Ty::Error), None);
    }
}
