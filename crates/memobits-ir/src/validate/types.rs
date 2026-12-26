use crate::ids::{FunctionId, TypeId};
use crate::program::{Program, ValidationError};
use crate::types::{
    Access, EntryOutcome, ErrorAncestry, ParameterType, Primitive, Type, TypeDef, TypeDefKind,
};
use crate::validate::push;
use std::collections::HashSet;

impl Program {
    pub(super) fn validate_types(&self, errors: &mut Vec<ValidationError>) {
        let mut paths = HashSet::new();
        let root = self
            .types
            .iter()
            .position(|ty| ty.error_ancestry == Some(ErrorAncestry::Root));
        for (index, definition) in self.types.iter().enumerate() {
            let mut report = |message: String| {
                errors.push(ValidationError {
                    function: None,
                    block: None,
                    message,
                });
            };
            if definition.span.start > definition.span.end {
                report("reversed type definition span".into());
            }
            let path = &definition.path;
            if path.package.is_empty()
                || path.name.is_empty()
                || path.module.is_empty()
                || path.module.iter().any(String::is_empty)
            {
                report("invalid canonical type path".into());
            }
            if !paths.insert(path) {
                report(format!("duplicate canonical type path '{}'", path.name));
            }
            match definition.error_ancestry {
                Some(ErrorAncestry::Root) => {
                    if Some(index) != root
                        || path.module != ["__prelude"]
                        || path.name != "Error"
                        || !matches!(&definition.kind, TypeDefKind::Struct { fields }
                            if matches!(fields.as_slice(), [field]
                                if field.name == "code" && field.ty == Type::Primitive(Primitive::U32)))
                    {
                        report("invalid compiler-known Error root".into());
                    }
                }
                Some(ErrorAncestry::Derived(parent)) => {
                    if !root.is_some_and(|root| {
                        self.has_error_ancestor(
                            &Type::Struct(TypeId(index as u32)),
                            &Type::Struct(TypeId(root as u32)),
                        )
                    }) {
                        report(format!(
                            "error type '{}' has no valid Error ancestor",
                            path.name
                        ));
                    }
                    if !matches!(
                        (&definition.kind, self.types.get(parent.0 as usize)),
                        (TypeDefKind::Struct { fields }, Some(TypeDef {
                            kind: TypeDefKind::Struct { fields: inherited }, ..
                        })) if fields.starts_with(inherited)
                    ) {
                        report(format!(
                            "error type '{}' does not preserve its parent's field prefix",
                            path.name
                        ));
                    }
                }
                None => {}
            }
            if let Some(outcome) = definition.entry_outcome {
                let valid = match &definition.kind {
                    TypeDefKind::Enum { variants } => {
                        let names = outcome.variants();
                        variants.len() == names.len()
                            && variants
                                .iter()
                                .zip(names)
                                .all(|(variant, name)| variant.name == *name)
                            && variants[0].payload.len() == 1
                            && match outcome {
                                EntryOutcome::Result => matches!(
                                    variants[1].payload.as_slice(),
                                    [Type::Struct(id)] if self.types.get(id.0 as usize)
                                        .is_some_and(|ty| ty.error_ancestry.is_some())
                                ),
                                EntryOutcome::Option => variants[1].payload.is_empty(),
                            }
                    }
                    _ => false,
                };
                if !valid {
                    report("invalid compiler-known entry outcome shape".into());
                }
            }
            match &definition.kind {
                TypeDefKind::Struct { fields } => {
                    let mut names = HashSet::new();
                    for field in fields {
                        if !names.insert(&field.name) {
                            report(format!(
                                "struct '{}' declares field '{}' more than once",
                                path.name, field.name
                            ));
                        }
                        if !self.valid_field_type(&field.ty) {
                            report(format!(
                                "field '{}' of struct '{}' must be a non-Unit primitive, a struct, an enum or an array of such types; reference fields are not supported",
                                field.name, path.name
                            ));
                        }
                    }
                }
                TypeDefKind::Enum { variants } => {
                    if variants.is_empty() {
                        report(format!("enum '{}' has no variants", path.name));
                    }
                    let mut names = HashSet::new();
                    for variant in variants {
                        if !names.insert(&variant.name) {
                            report(format!(
                                "enum '{}' declares variant '{}' more than once",
                                path.name, variant.name
                            ));
                        }
                        let valid = if let Some(inner) = definition.borrow_option_referent() {
                            self.valid_field_type(inner)
                        } else if let Some(payload) = definition.option_payload() {
                            if self.contains_borrow_option(payload) {
                                self.borrowed_string_option_count(payload) > 0
                            } else {
                                variants.iter().all(|variant| {
                                    variant.payload.iter().all(|ty| self.valid_field_type(ty))
                                })
                            }
                        } else {
                            // `List<T>?` from `pop()` carries a List payload.
                            variant.payload.iter().all(|ty| match ty {
                                Type::List(element) | Type::Box(element) => {
                                    self.valid_field_type(element)
                                        || matches!(element.as_ref(), Type::List(_) | Type::Box(_))
                                }
                                ty => self.valid_field_type(ty),
                            })
                        };
                        if !valid {
                            report(format!(
                                "payload of variant '{}' of enum '{}' must be non-Unit primitives, structs, enums or arrays of such types or a supported local borrow Option reference",
                                variant.name, path.name
                            ));
                        }
                    }
                }
            }
        }
        // A struct or enum that contains itself by value, directly or through
        // arrays, structs and enum payloads, has no finite size.
        for start in 0..self.types.len() {
            if self.type_reaches(start, start) {
                let what = match self.types[start].kind {
                    TypeDefKind::Struct { .. } => "struct",
                    TypeDefKind::Enum { .. } => "enum",
                };
                errors.push(ValidationError {
                    function: None,
                    block: None,
                    message: format!(
                        "{what} '{}' contains itself by value",
                        self.types[start].path.name
                    ),
                });
            }
        }
    }
}

pub(super) fn parameter_local_type(parameter: &ParameterType) -> Type {
    match parameter.access {
        Access::Owned => parameter.ty.clone(),
        access => Type::Reference {
            access,
            inner: Box::new(parameter.ty.clone()),
        },
    }
}

/// A parameter names its pointee type: a primitive or a fixed array of
/// primitives, passed by ownership, `borrow` or `share`.
pub(super) fn validate_parameter_type(
    type_count: usize,
    ty: &Type,
    errors: &mut Vec<ValidationError>,
    id: FunctionId,
    context: &str,
) {
    if matches!(ty, Type::Reference { .. }) {
        push(
            errors,
            id,
            None,
            format!("{context} type cannot be a reference"),
        );
    }
    validate_type_shape(type_count, ty, errors, id, context);
}

pub(super) fn validate_signature_value_type(
    type_count: usize,
    ty: &Type,
    errors: &mut Vec<ValidationError>,
    id: FunctionId,
    context: &str,
) {
    if matches!(ty, Type::Reference { .. }) {
        push(
            errors,
            id,
            None,
            format!("{context} type cannot be a reference"),
        );
    }
    validate_type_shape(type_count, ty, errors, id, context);
}

pub(super) fn validate_type_shape(
    type_count: usize,
    ty: &Type,
    errors: &mut Vec<ValidationError>,
    id: FunctionId,
    context: &str,
) {
    match ty {
        Type::List(element) | Type::Box(element) => match element.as_ref() {
            Type::Primitive(kind) if *kind != Primitive::Unit => {}
            Type::String | Type::EmbeddedBytes => {}
            Type::Array { .. }
            | Type::Struct(_)
            | Type::Enum(_)
            | Type::List(_)
            | Type::Box(_)
            | Type::Function(_) => validate_type_shape(type_count, element, errors, id, context),
            _ => push(errors, id, None, "unsupported List element type"),
        },
        Type::Primitive(_) | Type::String | Type::EmbeddedBytes => {}
        Type::Struct(type_id) | Type::Enum(type_id) => {
            if type_id.0 as usize >= type_count {
                push(
                    errors,
                    id,
                    None,
                    format!("{context} type {:?} is out of range", type_id),
                );
            }
        }
        Type::Function(signature) => {
            for parameter in &signature.parameters {
                validate_parameter_type(
                    type_count,
                    &parameter.ty,
                    errors,
                    id,
                    "function type parameter",
                );
            }
            validate_signature_value_type(
                type_count,
                &signature.result,
                errors,
                id,
                "function type result",
            );
        }
        Type::Reference { access, inner } => {
            if *access == Access::Owned {
                push(
                    errors,
                    id,
                    None,
                    format!("{context} reference cannot use Owned access"),
                );
            }
            if !(matches!(
                inner.as_ref(),
                Type::Primitive(_)
                    | Type::Function(_)
                    | Type::String
                    | Type::List(_)
                    | Type::Box(_)
                    | Type::Array { .. }
                    | Type::Struct(_)
                    | Type::Enum(_)
            ) || matches!(
                inner.as_ref(),
                Type::Reference {
                    access: Access::Borrow,
                    inner,
                } if **inner == Type::String
            )) {
                push(
                    errors,
                    id,
                    None,
                    format!(
                        "{context} reference must refer to a primitive value, an array or a struct"
                    ),
                );
            }
            if matches!(
                inner.as_ref(),
                Type::List(_) | Type::Box(_) | Type::Array { .. } | Type::Struct(_) | Type::Enum(_)
            ) {
                validate_type_shape(type_count, inner, errors, id, context);
            }
        }
        Type::Array { element, len: _ } => match element.as_ref() {
            Type::Primitive(p) if *p != Primitive::Unit => {}
            Type::String | Type::Function(_) => {}
            Type::Array { .. } | Type::Struct(_) | Type::Enum(_) | Type::List(_) | Type::Box(_) => {
                validate_type_shape(type_count, element, errors, id, context)
            }
            _ => push(
                errors,
                id,
                None,
                format!(
                    "{context} array element must be a non-Unit primitive, a struct or an array"
                ),
            ),
        },
    }
}
