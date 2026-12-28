use crate::ids::TypeId;
use crate::program::Program;
use crate::types::{
    Access, EntryOutcome, ErrorAncestry, Primitive, Signature, Type, TypeDef, TypeDefKind,
};
use std::collections::{HashMap, HashSet};

impl Program {
    /// Check the compiler-known error layout consumed by UTF-8 operations.
    pub fn utf8_error_layout(&self, error: TypeId) -> Option<()> {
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
        (def.path.module == ["__prelude"]
            && def.path.name == "Utf8Error"
            && code.name == "code"
            && code.ty == Type::Primitive(Primitive::U32)
            && offset.name == "offset"
            && self.types.get(parent.0 as usize)?.error_ancestry == Some(ErrorAncestry::Root)
            && self
                .types
                .get(option.0 as usize)?
                .is_scalar_option("i32?", Primitive::I32))
        .then_some(())
    }

    /// Check the compiler-known outcome layout consumed by the UTF-8 backend.
    pub fn utf8_outcome_error(&self, ty: &Type, success: &Type) -> Option<TypeId> {
        let Type::Enum(result) = ty else { return None };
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
        if ok.payload.as_slice() != std::slice::from_ref(success) {
            return None;
        }
        self.utf8_error_layout(*error)?;
        Some(*error)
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

    /// Return the option nesting depth if `ty` is one or more option layers
    /// wrapping a borrowed string (`&str?`, `&str??`, ...).
    pub fn borrowed_string_option_depth(&self, ty: &Type) -> Option<u32> {
        borrowed_string_option_depth_in(&self.types, ty)
    }

    /// Count borrowed-string option slots reachable by value inside `ty`.
    pub fn borrowed_string_option_count(&self, ty: &Type) -> usize {
        borrowed_string_option_count_in(&self.types, ty)
    }

    pub(crate) fn contains_borrow_option(&self, ty: &Type) -> bool {
        self.contains_borrow_option_inner(ty, &mut HashSet::new())
    }

    fn contains_borrow_option_inner(&self, ty: &Type, visited: &mut HashSet<TypeId>) -> bool {
        match ty {
            Type::Array { element, .. } | Type::Reference { inner: element, .. } => {
                self.contains_borrow_option_inner(element, visited)
            }
            Type::Function(signature) => self.signature_contains_borrow_option(signature),
            Type::Struct(id) | Type::Enum(id) => {
                if !visited.insert(*id) {
                    return false;
                }
                // This is reachability, so a completed subtree need not be visited
                // again when a different field or variant has the same type.
                self.types
                    .get(id.0 as usize)
                    .is_some_and(|definition| match &definition.kind {
                        TypeDefKind::Struct { fields } => fields
                            .iter()
                            .any(|field| self.contains_borrow_option_inner(&field.ty, visited)),
                        TypeDefKind::Enum { variants } => {
                            definition.borrow_option_referent().is_some()
                                || variants.iter().any(|variant| {
                                    variant.payload.iter().any(|payload| {
                                        self.contains_borrow_option_inner(payload, visited)
                                    })
                                })
                        }
                    })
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

/// Return the option nesting depth if `ty` is one or more option layers
/// wrapping a borrowed string (`&str?`, `&str??`, ...).
pub fn borrowed_string_option_depth_in(types: &[TypeDef], ty: &Type) -> Option<u32> {
    let Type::Enum(id) = ty else {
        return None;
    };
    let payload = types.get(id.0 as usize)?.option_payload()?;
    match payload {
        Type::Reference {
            access: Access::Borrow,
            inner,
        } if **inner == Type::String => Some(1),
        Type::Enum(_) => borrowed_string_option_depth_in(types, payload).map(|depth| depth + 1),
        _ => None,
    }
}

/// Count borrowed-string option slots reachable by value inside `ty`.
pub fn borrowed_string_option_count_in(types: &[TypeDef], ty: &Type) -> usize {
    borrowed_string_option_count_inner(types, ty, &mut HashMap::new())
}

fn borrowed_string_option_count_inner(
    types: &[TypeDef],
    ty: &Type,
    counts: &mut HashMap<TypeId, usize>,
) -> usize {
    if borrowed_string_option_depth_in(types, ty).is_some() {
        return 1;
    }
    match ty {
        Type::Struct(id) | Type::Enum(id) => {
            // Reuse the completed count for every occurrence, unlike the
            // Boolean reachability check. Zero breaks an invalid inline cycle
            // while the independent structural validator diagnoses it.
            if let Some(&count) = counts.get(id) {
                return count;
            }
            counts.insert(*id, 0);
            let count = types.get(id.0 as usize).map_or(0, |definition| {
                let count =
                    |payload: &Type| borrowed_string_option_count_inner(types, payload, counts);
                match &definition.kind {
                    TypeDefKind::Struct { fields } => fields
                        .iter()
                        .map(|field| &field.ty)
                        .map(count)
                        .fold(0usize, usize::saturating_add),
                    TypeDefKind::Enum { variants } => variants
                        .iter()
                        .flat_map(|variant| &variant.payload)
                        .map(count)
                        .fold(0usize, usize::saturating_add),
                }
            });
            counts.insert(*id, count);
            count
        }
        Type::Array { element, len } => {
            borrowed_string_option_count_inner(types, element, counts).saturating_mul(*len as usize)
        }
        _ => 0,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ids::CanonicalType;
    use crate::types::{FieldDef, VariantDef};
    use memobits_diagnostics::{SourceId, Span};

    fn test_span() -> Span {
        Span {
            source: SourceId(0),
            start: 0,
            end: 0,
        }
    }

    fn option_type(name: &str, payload: Type) -> TypeDef {
        TypeDef {
            path: CanonicalType {
                package: "test".into(),
                module: vec!["main".into()],
                name: name.into(),
            },
            span: test_span(),
            kind: TypeDefKind::Enum {
                variants: vec![
                    VariantDef {
                        name: "Some".into(),
                        payload: vec![payload],
                    },
                    VariantDef {
                        name: "None".into(),
                        payload: vec![],
                    },
                ],
            },
            error_ancestry: None,
            entry_outcome: Some(EntryOutcome::Option),
        }
    }

    #[test]
    fn borrowed_string_option_depth_and_count_cover_nested_types() {
        let borrow_str = Type::Reference {
            access: Access::Borrow,
            inner: Box::new(Type::String),
        };
        let opt1 = Type::Enum(TypeId(0));
        let opt2 = Type::Enum(TypeId(1));
        let holder = Type::Struct(TypeId(2));
        let outer_enum = Type::Enum(TypeId(3));

        let types = vec![
            option_type("(borrow str)?", borrow_str),
            option_type("((borrow str)?)?", opt1.clone()),
            TypeDef {
                path: CanonicalType {
                    package: "test".into(),
                    module: vec!["main".into()],
                    name: "Holder".into(),
                },
                span: test_span(),
                kind: TypeDefKind::Struct {
                    fields: vec![
                        FieldDef {
                            name: "a".into(),
                            ty: opt1.clone(),
                            public: true,
                        },
                        FieldDef {
                            name: "b".into(),
                            ty: Type::Array {
                                element: Box::new(opt2.clone()),
                                len: 3,
                            },
                            public: true,
                        },
                    ],
                },
                error_ancestry: None,
                entry_outcome: None,
            },
            TypeDef {
                path: CanonicalType {
                    package: "test".into(),
                    module: vec!["main".into()],
                    name: "Outer".into(),
                },
                span: test_span(),
                kind: TypeDefKind::Enum {
                    variants: vec![VariantDef {
                        name: "Wrap".into(),
                        payload: vec![holder.clone()],
                    }],
                },
                error_ancestry: None,
                entry_outcome: None,
            },
        ];

        assert_eq!(borrowed_string_option_depth_in(&types, &opt1), Some(1));
        assert_eq!(borrowed_string_option_depth_in(&types, &opt2), Some(2));
        assert_eq!(borrowed_string_option_depth_in(&types, &holder), None);
        assert_eq!(borrowed_string_option_count_in(&types, &opt2), 1);
        assert_eq!(borrowed_string_option_count_in(&types, &holder), 4);
        assert_eq!(borrowed_string_option_count_in(&types, &outer_enum), 4);
    }

    #[test]
    fn repeated_enum_payloads_reuse_work_and_count_each_slot() {
        let mut program = Program::default();
        program.types.push(option_type(
            "(borrow string)?",
            Type::Reference {
                access: Access::Borrow,
                inner: Box::new(Type::String),
            },
        ));
        let mut child = Type::Enum(TypeId(0));
        for i in 1..=30 {
            let mut parent = option_type(&format!("Layer{i}"), child);
            parent.entry_outcome = None;
            let TypeDefKind::Enum { variants } = &mut parent.kind else {
                unreachable!()
            };
            variants[1].payload = variants[0].payload.clone();
            program.types.push(parent);
            child = Type::Enum(TypeId(i));
        }
        assert!(program.contains_borrow_option(&child));
        assert_eq!(program.borrowed_string_option_count(&child), 1 << 30);
        // Negative reachability must also visit each shared subtree once.
        program.types[0] = option_type("string?", Type::String);
        assert!(!program.contains_borrow_option(&child));
        assert_eq!(program.borrowed_string_option_count(&child), 0);
    }
}
