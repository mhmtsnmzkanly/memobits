use crate::ids::TypeId;
use crate::program::Program;
use crate::types::{
    Access, EntryOutcome, ErrorAncestry, Primitive, Signature, Type, TypeDef, TypeDefKind,
};
use std::collections::HashSet;

impl Program {
    /// Check the compiler-known error layout consumed by the UTF-8 backend.
    pub fn utf8_outcome_error(&self, ty: &Type, success: &Type) -> Option<TypeId> {
        let Type::Enum(result) = ty else {
            return None;
        };
        let result = self.types.get(result.0 as usize)?;
        if result.entry_outcome != Some(EntryOutcome::Result) {
            return None;
        }
        let TypeDefKind::Enum { variants } = &result.kind else {
            return None;
        };
        let [ok, err] = variants.as_slice() else {
            return None;
        };
        let [Type::Struct(error)] = err.payload.as_slice() else {
            return None;
        };
        let def = self.types.get(error.0 as usize)?;
        let TypeDefKind::Struct { fields } = &def.kind else {
            return None;
        };
        let [code, offset] = fields.as_slice() else {
            return None;
        };
        let Type::Enum(option) = offset.ty else {
            return None;
        };
        let Some(ErrorAncestry::Derived(parent)) = def.error_ancestry else {
            return None;
        };
        (ok.payload.as_slice() == std::slice::from_ref(success)
            && def.path.module == ["__prelude"]
            && def.path.name == "Utf8Error"
            && code.name == "code"
            && code.ty == Type::Primitive(Primitive::U32)
            && offset.name == "offset"
            && self.types.get(parent.0 as usize)?.error_ancestry == Some(ErrorAncestry::Root)
            && self
                .types
                .get(option.0 as usize)?
                .is_scalar_option("i32?", Primitive::I32))
        .then_some(*error)
    }

    pub(crate) fn is_borrow_option(&self, ty: &Type) -> bool {
        matches!(ty, Type::Enum(id) if self.types.get(id.0 as usize)
            .and_then(TypeDef::borrow_option_referent).is_some())
    }

    pub(crate) fn is_borrow_string_option(&self, ty: &Type) -> bool {
        let Type::Enum(id) = ty else {
            return false;
        };
        let Some(definition) = self.types.get(id.0 as usize) else {
            return false;
        };
        if definition
            .borrow_option_referent()
            .is_some_and(|referent| *referent == Type::String)
        {
            return true;
        }
        definition
            .option_payload()
            .is_some_and(|payload| self.is_borrow_string_option(payload))
    }

    pub(crate) fn borrowed_string_option_count(&self, ty: &Type) -> usize {
        self.borrowed_string_option_count_inner(ty, &mut HashSet::new())
    }

    fn borrowed_string_option_count_inner(&self, ty: &Type, active: &mut HashSet<TypeId>) -> usize {
        if self.is_borrow_string_option(ty) {
            return 1;
        }
        match ty {
            Type::Struct(id) | Type::Enum(id) => {
                if !active.insert(*id) {
                    return 0;
                }
                let count = self.types.get(id.0 as usize).map_or(0, |definition| {
                    let payloads = match &definition.kind {
                        TypeDefKind::Struct { fields } => {
                            fields.iter().map(|field| &field.ty).collect::<Vec<_>>()
                        }
                        TypeDefKind::Enum { variants } => variants
                            .iter()
                            .flat_map(|variant| variant.payload.iter())
                            .collect::<Vec<_>>(),
                    };
                    payloads
                        .into_iter()
                        .map(|payload| self.borrowed_string_option_count_inner(payload, active))
                        .fold(0usize, usize::saturating_add)
                });
                active.remove(id);
                count
            }
            Type::Array { element, len } => self
                .borrowed_string_option_count_inner(element, active)
                .saturating_mul(*len as usize),
            _ => 0,
        }
    }

    pub(crate) fn contains_borrow_option(&self, ty: &Type) -> bool {
        self.contains_borrow_option_inner(ty, &mut HashSet::new())
    }

    fn contains_borrow_option_inner(&self, ty: &Type, active: &mut HashSet<TypeId>) -> bool {
        match ty {
            Type::Array { element, .. } | Type::Reference { inner: element, .. } => {
                self.contains_borrow_option_inner(element, active)
            }
            Type::Function(signature) => self.signature_contains_borrow_option(signature),
            Type::Struct(id) | Type::Enum(id) => {
                if !active.insert(*id) {
                    return false;
                }
                let contains = self.types.get(id.0 as usize).is_some_and(|definition| {
                    match &definition.kind {
                        TypeDefKind::Struct { fields } => fields
                            .iter()
                            .any(|field| self.contains_borrow_option_inner(&field.ty, active)),
                        TypeDefKind::Enum { variants } => {
                            definition.borrow_option_referent().is_some()
                                || variants.iter().any(|variant| {
                                    variant.payload.iter().any(|payload| {
                                        self.contains_borrow_option_inner(payload, active)
                                    })
                                })
                        }
                    }
                });
                active.remove(id);
                contains
            }
            _ => false,
        }
    }

    pub(crate) fn signature_contains_borrow_option(&self, signature: &Signature) -> bool {
        let borrowed_result = self.borrowed_string_option_count(&signature.result) > 0
            && self.contains_borrow_option(&signature.result);
        let source_is_valid = signature
            .borrowed_result_source
            .and_then(|source| signature.parameters.get(source))
            .is_some_and(|parameter| {
                matches!(parameter.access, Access::Borrow | Access::Share)
                    && parameter.ty == Type::String
            });
        (self.contains_borrow_option(&signature.result) && !(borrowed_result && source_is_valid))
            || (borrowed_result != signature.borrowed_result_source.is_some())
            || (signature.borrowed_result_source.is_some() && !source_is_valid)
            || signature
                .parameters
                .iter()
                .any(|parameter| self.contains_borrow_option(&parameter.ty))
    }

    pub(crate) fn valid_field_type(&self, ty: &Type) -> bool {
        field_type_is_valid(ty, self.types.len())
            && (!self.contains_borrow_option(ty) || self.borrowed_string_option_count(ty) > 0)
    }

    pub(crate) fn has_error_ancestor(&self, actual: &Type, expected: &Type) -> bool {
        let (Type::Struct(mut child), Type::Struct(ancestor)) = (actual, expected) else {
            return false;
        };
        if child == *ancestor {
            return false;
        }
        // Validation also runs on IR with malformed or cyclic parent links.
        for _ in &self.types {
            let Some(ErrorAncestry::Derived(parent)) = self
                .types
                .get(child.0 as usize)
                .and_then(|ty| ty.error_ancestry)
            else {
                break;
            };
            if parent == *ancestor {
                return true;
            }
            child = parent;
        }
        false
    }

    /// Whether type `from` contains type `to` by value (one or more steps).
    pub(crate) fn type_reaches(&self, from: usize, to: usize) -> bool {
        let mut seen = HashSet::new();
        let mut pending = vec![from];
        let mut first = true;
        while let Some(current) = pending.pop() {
            if !first && current == to {
                return true;
            }
            first = false;
            if !seen.insert(current) {
                continue;
            }
            match &self.types[current].kind {
                TypeDefKind::Struct { fields } => {
                    for field in fields {
                        collect_struct_ids(&field.ty, &mut pending, self.types.len());
                    }
                }
                TypeDefKind::Enum { variants } => {
                    for ty in variants.iter().flat_map(|variant| &variant.payload) {
                        collect_struct_ids(ty, &mut pending, self.types.len());
                    }
                }
            }
        }
        false
    }
}

fn collect_struct_ids(ty: &Type, out: &mut Vec<usize>, count: usize) {
    match ty {
        Type::Struct(id) | Type::Enum(id) if (id.0 as usize) < count => out.push(id.0 as usize),
        Type::Array { element, .. } => collect_struct_ids(element, out, count),
        _ => {}
    }
}

/// Field, payload and array-element types: non-Unit primitives, structs and enums in range, and
/// arrays of those, at any depth.
pub(crate) fn field_type_is_valid(ty: &Type, type_count: usize) -> bool {
    match ty {
        Type::Primitive(kind) => *kind != Primitive::Unit,
        Type::String | Type::Function(_) => true,
        Type::Struct(id) | Type::Enum(id) => (id.0 as usize) < type_count,
        Type::Array { element, .. } | Type::List(element) | Type::Box(element) => {
            field_type_is_valid(element, type_count)
        }
        _ => false,
    }
}
