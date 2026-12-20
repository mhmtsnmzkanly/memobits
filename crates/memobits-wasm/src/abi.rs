//! Shared export types for core emission and the optional Component wrapper.
//! These describe boundary values. The two encoders own their physical layouts.
use memobits_entry_abi::Scalar;
use memobits_ir::{Primitive, Type, TypeDef, TypeDefKind};
use wasm_encoder::{PrimitiveValType as Wit, ValType as Core};

/// Unit has no result slot. Parameter validation is specific to the boundary.
#[derive(Debug, Clone, Copy)]
pub struct PrimitiveAbi {
    pub scalar: Scalar,
    pub core: Option<Core>,
    pub wit: Option<Wit>,
}

pub fn primitive_abi(kind: Primitive) -> PrimitiveAbi {
    use Primitive::*;
    let (scalar, core, wit) = match kind {
        Unit => {
            return PrimitiveAbi {
                scalar: Scalar::Unit,
                core: None,
                wit: None,
            }
        }
        Bool => (Scalar::Bool, Core::I32, Wit::Bool),
        Char => (Scalar::Char, Core::I32, Wit::Char),
        I8 => (Scalar::I8, Core::I32, Wit::S8),
        I16 => (Scalar::I16, Core::I32, Wit::S16),
        I32 => (Scalar::I32, Core::I32, Wit::S32),
        I64 => (Scalar::I64, Core::I64, Wit::S64),
        U8 => (Scalar::U8, Core::I32, Wit::U8),
        U16 => (Scalar::U16, Core::I32, Wit::U16),
        U32 => (Scalar::U32, Core::I32, Wit::U32),
        U64 => (Scalar::U64, Core::I64, Wit::U64),
        F32 => (Scalar::F32, Core::F32, Wit::F32),
        F64 => (Scalar::F64, Core::F64, Wit::F64),
    };
    PrimitiveAbi {
        scalar,
        core: Some(core),
        wit: Some(wit),
    }
}

/// Error records flatten into leaves. Unit and unsupported payloads have no leaf.
pub fn outcome_field_scalar(types: &[TypeDef], ty: &Type) -> Option<Scalar> {
    if let Type::List(element) = ty {
        return outcome_field_scalar(types, element)?.as_list();
    }
    if let Type::Enum(id) = ty {
        let TypeDefKind::Enum { variants } = &types.get(id.0 as usize)?.kind else {
            return None;
        };
        if variants.is_empty() {
            return None;
        }
        let has_payload = variants.iter().any(|variant| !variant.payload.is_empty());
        if has_payload && outcome_enum_cases(types, ty).is_none() {
            return None;
        }
        return Some(match (has_payload, variants.len()) {
            (false, 0..=256) => Scalar::Enum8,
            (false, 257..=65_536) => Scalar::Enum16,
            (false, _) => Scalar::Enum32,
            (true, 0..=256) => Scalar::Variant8,
            (true, 257..=65_536) => Scalar::Variant16,
            (true, _) => Scalar::Variant32,
        });
    }
    match ty {
        Type::String => Some(Scalar::String),
        Type::Primitive(p) if *p != Primitive::Unit => Some(primitive_abi(*p).scalar),
        _ => None,
    }
}

/// Ordered case descriptors shared by the metadata writer and WIT verifier.
pub fn outcome_enum_cases(types: &[TypeDef], ty: &Type) -> Option<String> {
    let Type::Enum(id) = ty else { return None };
    let TypeDefKind::Enum { variants } = &types.get(id.0 as usize)?.kind else {
        return None;
    };
    if variants.is_empty() {
        return None;
    }
    let mut shared_payload = None;
    let mut cases = Vec::with_capacity(variants.len());
    for variant in variants {
        let descriptor = match variant.payload.as_slice() {
            [] => variant.name.clone(),
            [Type::Primitive(primitive)] if *primitive != Primitive::Unit => {
                let scalar = primitive_abi(*primitive).scalar;
                if shared_payload.is_some_and(|known| known != scalar) {
                    return None;
                }
                shared_payload = Some(scalar);
                format!("{}:{}", variant.name, scalar as u8)
            }
            _ => return None,
        };
        cases.push(descriptor);
    }
    Some(cases.join("|"))
}

#[cfg(test)]
mod tests {
    use super::*;
    use memobits_diagnostics::{SourceId, Span};
    use memobits_ir::{CanonicalType, TypeId, VariantDef};

    #[test]
    fn core_slots_preserve_distinct_logical_and_wit_types() {
        use Primitive::*;
        for (kind, slot, wit, tag) in [
            (Bool, Core::I32, Wit::Bool, 1),
            (I8, Core::I32, Wit::S8, 2),
            (I16, Core::I32, Wit::S16, 3),
            (I32, Core::I32, Wit::S32, 4),
            (I64, Core::I64, Wit::S64, 5),
            (U8, Core::I32, Wit::U8, 6),
            (U16, Core::I32, Wit::U16, 7),
            (U32, Core::I32, Wit::U32, 8),
            (U64, Core::I64, Wit::U64, 9),
            (F32, Core::F32, Wit::F32, 10),
            (F64, Core::F64, Wit::F64, 11),
            (Char, Core::I32, Wit::Char, 12),
        ] {
            let abi = primitive_abi(kind);
            assert_eq!(abi.scalar as u8, tag);
            assert_eq!(abi.core, Some(slot));
            assert_eq!(abi.wit, Some(wit));
        }
        let unit = primitive_abi(Unit);
        assert_eq!(unit.scalar, Scalar::Unit);
        assert_eq!((unit.core, unit.wit), (None, None));
        assert_eq!(outcome_field_scalar(&[], &Type::Primitive(Unit)), None);
    }

    #[test]
    fn error_fields_keep_case_order_and_reject_mixed_payloads_in_the_same_slot() {
        let case = |name: &str, payload| VariantDef {
            name: name.into(),
            payload,
        };
        let definition = |last| TypeDef {
            path: CanonicalType {
                package: "app".into(),
                module: vec![],
                name: "Mode".into(),
            },
            span: Span {
                source: SourceId(0),
                start: 0,
                end: 0,
            },
            error_ancestry: None,
            entry_outcome: None,
            kind: TypeDefKind::Enum {
                variants: vec![
                    case("Empty", vec![]),
                    case("Read", vec![Type::Primitive(Primitive::U32)]),
                    case("Write", vec![Type::Primitive(last)]),
                ],
            },
        };
        let ty = Type::Enum(TypeId(0));
        let valid = [definition(Primitive::U32)];
        assert_eq!(outcome_field_scalar(&valid, &ty), Some(Scalar::Variant8));
        assert_eq!(
            outcome_enum_cases(&valid, &ty).as_deref(),
            Some("Empty|Read:8|Write:8")
        );
        let invalid = [definition(Primitive::I32)];
        assert_eq!(outcome_field_scalar(&invalid, &ty), None);
        assert_eq!(outcome_enum_cases(&invalid, &ty), None);
        assert_eq!(
            outcome_field_scalar(&[], &Type::List(Box::new(Type::String))),
            Some(Scalar::ListString)
        );
    }
}
