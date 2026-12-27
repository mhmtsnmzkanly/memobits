//! Shared export types for core emission and the optional Component wrapper.
//! These describe boundary values. The two encoders own their physical layouts.
use memobits_entry_abi::Scalar;
use memobits_ir::{Primitive, Type, TypeDef, TypeDefKind};
use std::collections::HashSet;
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

/// Check whether a field can be stored in a Core outcome Error record.
/// This checks the logical field type only. Callers still need to validate
/// the enclosing Error definition and calculate its physical layout.
/// Component adapters also support borrowed options outside this contract.
pub fn error_record_field_supported(types: &[TypeDef], ty: &Type) -> bool {
    fn supported(types: &[TypeDef], ty: &Type, visiting: &mut HashSet<u32>) -> bool {
        match ty {
            Type::Primitive(Primitive::Unit) => false,
            Type::Primitive(_) | Type::String => true,
            Type::Enum(id) => outcome_enum(types, *id).is_some(),
            Type::List(_) => list_supported(ty, 0),
            Type::Array { element, len } => *len != 0 && supported(types, element, visiting),
            Type::Struct(id) => {
                if !visiting.insert(id.0) {
                    return false;
                }
                let result = types.get(id.0 as usize).is_some_and(|definition| {
                    definition.error_ancestry.is_none()
                        && matches!(&definition.kind, TypeDefKind::Struct { fields }
                            if !fields.is_empty()
                                && fields.iter().all(|field| supported(types, &field.ty, visiting)))
                });
                visiting.remove(&id.0);
                result
            }
            _ => false,
        }
    }
    fn list_supported(ty: &Type, depth: u8) -> bool {
        match ty {
            Type::List(element) if depth < 16 => list_supported(element, depth + 1),
            Type::Primitive(primitive) => *primitive != Primitive::Unit,
            Type::String => true,
            _ => false,
        }
    }
    supported(types, ty, &mut HashSet::new())
}

/// An outcome enum has a tag and at most one common scalar payload type.
/// Both encoders choose their own physical offsets and tag widths.
pub struct OutcomeEnum<'a> {
    variants: &'a [memobits_ir::VariantDef],
    pub payload: Option<Primitive>,
}

pub fn outcome_enum(types: &[TypeDef], id: memobits_ir::TypeId) -> Option<OutcomeEnum<'_>> {
    let TypeDefKind::Enum { variants } = &types.get(id.0 as usize)?.kind else {
        return None;
    };
    if variants.is_empty() {
        return None;
    }
    let mut payload = None;
    for variant in variants {
        match variant.payload.as_slice() {
            [] => {}
            [Type::Primitive(p)]
                if *p != Primitive::Unit && payload.is_none_or(|known| known == *p) =>
            {
                payload = Some(*p);
            }
            _ => return None,
        }
    }
    Some(OutcomeEnum { variants, payload })
}

/// Error records flatten into leaves. Unit and unsupported payloads have no leaf.
pub fn outcome_field_scalar(types: &[TypeDef], ty: &Type) -> Option<Scalar> {
    if let Type::List(element) = ty {
        return outcome_field_scalar(types, element)?.as_list();
    }
    if let Type::Enum(id) = ty {
        let shape = outcome_enum(types, *id)?;
        return Some(match (shape.payload.is_some(), shape.variants.len()) {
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
    let shape = outcome_enum(types, *id)?;
    let mut cases = Vec::with_capacity(shape.variants.len());
    for variant in shape.variants {
        if variant.payload.is_empty() {
            cases.push(variant.name.clone());
        } else {
            let scalar = primitive_abi(shape.payload?).scalar;
            cases.push(format!("{}:{}", variant.name, scalar as u8));
        }
    }
    Some(cases.join("|"))
}

/// Finite public data trees only. A list breaks an inline layout cycle
/// but does not break recursion in a by-value transport schema.
pub fn row_list(program: &memobits_ir::Program, ty: &Type) -> bool {
    fn data(
        program: &memobits_ir::Program,
        ty: &Type,
        active: &mut HashSet<u32>,
        depth: usize,
    ) -> bool {
        match ty {
            Type::Primitive(p) => *p != Primitive::Unit,
            Type::String => true,
            Type::List(element) if depth < 16 => data(program, element, active, depth + 1),
            Type::Struct(id) if active.len() < 32 => {
                let Some(definition) = program.types.get(id.0 as usize) else {
                    return false;
                };
                let TypeDefKind::Struct { fields } = &definition.kind else {
                    return false;
                };
                if !super::abi_support::package_path_supported(definition) || !active.insert(id.0) {
                    return false;
                }
                let ok = !fields.is_empty()
                    && fields
                        .iter()
                        .all(|field| field.public && data(program, &field.ty, active, 0));
                active.remove(&id.0);
                ok
            }
            _ => false,
        }
    }
    matches!(ty, Type::List(_))
        && matches!(super::abi_support::component_list_leaf(ty), Type::Struct(_))
        && data(program, ty, &mut HashSet::new(), 0)
}

/// Logical export shape. Physical field offsets stay with each encoder.
pub struct ExportPlan<'a> {
    pub signature: &'a memobits_ir::Signature,
    pub string: bool,
    pub list: bool,
    pub record_or_array: bool,
}

impl<'a> ExportPlan<'a> {
    pub const MAX_FLAT_PARAMS: usize = 16;

    pub fn new(signature: &'a memobits_ir::Signature) -> Self {
        let mut plan = Self {
            signature,
            string: signature.borrowed_result_source.is_some(),
            list: false,
            record_or_array: false,
        };
        for ty in signature
            .parameters
            .iter()
            .map(|p| &p.ty)
            .chain([signature.result.as_ref()])
        {
            match ty {
                Type::String => plan.string = true,
                Type::List(_) => plan.list = true,
                Type::Struct(_) | Type::Array { .. } => plan.record_or_array = true,
                _ => {}
            }
        }
        plan
    }

    fn types(&self) -> impl Iterator<Item = &'a Type> {
        self.signature
            .parameters
            .iter()
            .map(|p| &p.ty)
            .chain([self.signature.result.as_ref()])
    }

    /// Nominal resolution requires source visibility information from the client.
    pub fn has_variant(&self, mut nominal: impl FnMut(&Type) -> bool) -> bool {
        self.types()
            .any(|ty| matches!(ty, Type::Enum(_)) && nominal(ty))
    }

    /// The package reserve/release pair also serves borrowed argument storage.
    pub fn package_hooks(&self, program: &memobits_ir::Program) -> bool {
        use super::abi_support::*;
        self.signature
            .parameters
            .iter()
            .any(|p| p.access != memobits_ir::Access::Owned)
            || self.types().any(|ty| {
                *ty == Type::String
                    || package_list_supported(program, ty)
                    || matches!(ty, Type::Struct(_)) && !is_empty_struct(program, ty)
                    || package_enum_supported(program, ty)
                    || package_array_supported(program, ty)
            })
    }

    /// Owned transfers need memory and cleanup, including text in outcome errors.
    pub fn component_hooks(&self, program: &memobits_ir::Program) -> bool {
        use super::abi_support::*;
        self.types().any(|ty| match ty {
            Type::String | Type::Struct(_) => true,
            Type::List(_) => component_list_supported(ty) || row_list(program, ty),
            Type::Array { .. } => component_array_supported(program, ty),
            Type::Enum(_) => component_enum_supported(program, ty),
            _ => false,
        }) || super::component_outcome_has_string_error(program, &self.signature.result)
    }
}

pub fn wit_name(name: &str) -> Result<String, String> {
    if !name.is_ascii() {
        return Err(format!("component identifier '{name}' must be ASCII"));
    }
    let chars: Vec<char> = name.chars().collect();
    let mut result = String::new();
    for (i, &ch) in chars.iter().enumerate() {
        if ch == '_' || ch == '-' {
            if !result.is_empty() && !result.ends_with('-') {
                result.push('-');
            }
            continue;
        }
        if !ch.is_ascii_alphanumeric() {
            return Err(format!("invalid component identifier '{name}'"));
        }
        let prev = i.checked_sub(1).and_then(|j| chars.get(j)).copied();
        let next = chars.get(i + 1).copied();
        let boundary = ch.is_ascii_uppercase()
            && (prev.is_some_and(|p| p.is_ascii_lowercase() || p.is_ascii_digit())
                || (prev.is_some_and(|p| p.is_ascii_uppercase())
                    && next.is_some_and(|n| n.is_ascii_lowercase())));
        if boundary && !result.is_empty() && !result.ends_with('-') {
            result.push('-');
        }
        result.push(ch.to_ascii_lowercase());
    }
    while result.ends_with('-') {
        result.pop();
    }
    if result
        .split('-')
        .any(|part| !part.starts_with(|c: char| c.is_ascii_lowercase()))
    {
        return Err(format!("invalid component identifier '{name}'"));
    }
    Ok(result)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn hook_selection_tracks_ownership_and_aggregate_results() {
        use memobits_ir::{Access, ParameterType, Program, Signature};
        let program = Program::default();
        let mut signature = Signature {
            parameters: vec![ParameterType {
                access: Access::Owned,
                ty: Type::Primitive(Primitive::I32),
            }],
            result: Box::new(Type::Primitive(Primitive::Unit)),
            borrowed_result_source: None,
        };
        assert!(!ExportPlan::new(&signature).package_hooks(&program));
        assert!(!ExportPlan::new(&signature).component_hooks(&program));
        signature.parameters[0].access = Access::Share;
        assert!(ExportPlan::new(&signature).package_hooks(&program));
        signature.parameters.clear();
        for ty in [
            Type::String,
            Type::List(Box::new(Type::String)),
            Type::Array {
                element: Box::new(Type::Primitive(Primitive::I32)),
                len: 2,
            },
        ] {
            *signature.result = ty;
            let plan = ExportPlan::new(&signature);
            assert!(plan.package_hooks(&program));
            assert!(plan.component_hooks(&program));
        }
    }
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
