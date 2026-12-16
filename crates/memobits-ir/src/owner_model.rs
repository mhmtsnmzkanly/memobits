use crate::program::Program;
use crate::types::{Type, TypeDef, TypeDefKind};
use std::collections::HashSet;

/// Field classification used by the shared transport predicate.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum OwnerFieldShape {
    String,
    Primitive,
    /// A nominal struct (or non-empty fixed array of them) that is itself
    /// admitted by the predicate.
    Owner,
    /// A tuple that owns heap storage but is not an admitted nominal owner.
    Heap,
    /// An enum that owns heap storage and is cleaned up type-directed.
    HeapEnum,
    Other,
}

/// A view of one type for the shared transport predicate. Crates with their
/// own type representation implement [`OwnerTypeModel`] to classify types;
/// the rule and its recursion live only here.
pub enum OwnerTyView<'a, T> {
    String,
    Primitive,
    /// A tuple that owns heap storage (a String or List somewhere inside).
    Heap,
    /// An enum that owns heap storage (a String or List somewhere inside).
    HeapEnum,
    /// A nominal struct id (never a tuple or enum).
    Struct(u32),
    /// A fixed array; `nonempty` is false for zero-length arrays.
    Array {
        element: &'a T,
        nonempty: bool,
    },
    Other,
}

/// A nominal struct definition as seen by the shared predicate.
pub struct OwnerStructDef<T> {
    pub has_error_ancestry: bool,
    pub fields: Vec<T>,
}

/// Adapter over a type representation: classifies a type and looks up
/// nominal struct definitions. Tuples and enums are not nominal structs.
pub trait OwnerTypeModel {
    type Ty;
    fn tuple_fields(&self, ty: &Self::Ty) -> Option<(u32, Vec<Self::Ty>)>;
    fn owns_heap(&self, ty: &Self::Ty) -> bool;
    fn view<'a>(&self, ty: &'a Self::Ty) -> OwnerTyView<'a, Self::Ty>;
    fn nominal_struct(&self, id: u32) -> Option<OwnerStructDef<Self::Ty>>;
}

/// The single shape rule for a String-owning nominal struct admitted for
/// by-value transport (derived Errors included; their own field limits are a
/// layout rule): every field is `String`, a
/// primitive, or a nested admitted owner (recursively, including non-empty
/// fixed arrays of owners), and at least one field is a `String` or a nested
/// owner. Recursive by-value types are never admitted.
pub fn is_nominal_string_owner<M: OwnerTypeModel>(model: &M, id: u32) -> bool {
    admitted(model, id, &mut HashSet::new())
}

fn admitted<M: OwnerTypeModel>(model: &M, id: u32, visited: &mut HashSet<u32>) -> bool {
    let Some(definition) = model.nominal_struct(id) else {
        return false;
    };
    if !visited.insert(id) {
        return false;
    }
    let result = {
        let mut owns = false;
        let mut admitted_fields = true;
        for field in &definition.fields {
            match field_shape(model, field, visited) {
                OwnerFieldShape::String | OwnerFieldShape::Owner | OwnerFieldShape::HeapEnum => {
                    owns = true
                }
                OwnerFieldShape::Primitive | OwnerFieldShape::Heap => {}
                OwnerFieldShape::Other => {
                    admitted_fields = false;
                    break;
                }
            }
        }
        admitted_fields && owns
    };
    visited.remove(&id);
    result
}

/// A nominal struct (no Error ancestry) whose fields are all plain data or
/// further plain structs: it owns no heap storage.
fn plain_struct<M: OwnerTypeModel>(model: &M, id: u32, visited: &mut HashSet<u32>) -> bool {
    let Some(definition) = model.nominal_struct(id) else {
        return false;
    };
    if definition.has_error_ancestry || !visited.insert(id) {
        return false;
    }
    let result = definition.fields.iter().all(|field| {
        matches!(
            field_shape(model, field, visited),
            OwnerFieldShape::Primitive
        )
    });
    visited.remove(&id);
    result
}

fn field_shape<M: OwnerTypeModel>(
    model: &M,
    ty: &M::Ty,
    visited: &mut HashSet<u32>,
) -> OwnerFieldShape {
    match model.view(ty) {
        OwnerTyView::String => OwnerFieldShape::String,
        OwnerTyView::Primitive => OwnerFieldShape::Primitive,
        OwnerTyView::Heap => OwnerFieldShape::Heap,
        OwnerTyView::HeapEnum => OwnerFieldShape::HeapEnum,
        OwnerTyView::Struct(child) if admitted(model, child, visited) => OwnerFieldShape::Owner,
        // A nested nominal struct that holds only plain data is copied with
        // its owner and needs no cleanup of its own.
        OwnerTyView::Struct(child) if plain_struct(model, child, visited) => {
            OwnerFieldShape::Primitive
        }
        OwnerTyView::Array {
            element,
            nonempty: true,
        } => match field_shape(model, element, visited) {
            OwnerFieldShape::String | OwnerFieldShape::Owner => OwnerFieldShape::Owner,
            _ => OwnerFieldShape::Other,
        },
        _ => OwnerFieldShape::Other,
    }
}

/// Adapter for the IR type definitions.
struct IrOwnerModel<'t>(&'t [TypeDef]);

impl OwnerTypeModel for IrOwnerModel<'_> {
    type Ty = Type;
    fn tuple_fields(&self, ty: &Type) -> Option<(u32, Vec<Type>)> {
        let Type::Struct(id) = ty else { return None };
        let def = self.0.get(id.0 as usize)?;
        let TypeDefKind::Struct { fields } = &def.kind else {
            return None;
        };
        (def.path.module.as_slice() == ["\0tuple"])
            .then(|| (id.0, fields.iter().map(|f| f.ty.clone()).collect()))
    }
    fn owns_heap(&self, ty: &Type) -> bool {
        matches!(ty, Type::String | Type::List(_) | Type::Box(_))
            || owns_string_aggregate_in(self.0, ty)
    }
    fn view<'a>(&self, ty: &'a Type) -> OwnerTyView<'a, Type> {
        match ty {
            Type::String | Type::List(_) | Type::Box(_) => OwnerTyView::String,
            Type::Primitive(_) => OwnerTyView::Primitive,
            Type::Enum(_) if owns_string_aggregate_in(self.0, ty) => OwnerTyView::HeapEnum,
            Type::Enum(_) => OwnerTyView::Primitive,

            Type::Struct(id)
                if self
                    .0
                    .get(id.0 as usize)
                    .is_some_and(|definition| definition.path.module.as_slice() == ["\0tuple"]) =>
            {
                if self.owns_heap(ty) {
                    OwnerTyView::Heap
                } else {
                    OwnerTyView::Primitive
                }
            }
            Type::Struct(id) => OwnerTyView::Struct(id.0),
            Type::Array { element, len } => OwnerTyView::Array {
                element,
                nonempty: *len != 0,
            },
            _ => OwnerTyView::Other,
        }
    }
    fn nominal_struct(&self, id: u32) -> Option<OwnerStructDef<Type>> {
        let definition = self.0.get(id as usize)?;
        let TypeDefKind::Struct { fields } = &definition.kind else {
            return None;
        };
        if definition.path.module.as_slice() == ["\0tuple"] {
            return None;
        }
        Some(OwnerStructDef {
            has_error_ancestry: definition.error_ancestry.is_some(),
            fields: fields.iter().map(|field| field.ty.clone()).collect(),
        })
    }
}

/// "String-owning aggregate admitted for by-value transport": a String-owning
/// tuple, or a nominal struct admitted by [`is_nominal_string_owner`].
pub fn is_string_owner_transport(types: &[TypeDef], ty: &Type) -> bool {
    let Type::Struct(id) = ty else {
        return false;
    };
    match types.get(id.0 as usize) {
        Some(definition) if definition.path.module.as_slice() == ["\0tuple"] => {
            tuple_owns_string_in(types, id.0)
        }
        _ => is_nominal_string_owner(&IrOwnerModel(types), id.0),
    }
}

pub(crate) fn tuple_owns_string(program: &Program, id: u32) -> bool {
    tuple_owns_string_in(&program.types, id)
}

fn tuple_owns_string_in(types: &[TypeDef], id: u32) -> bool {
    // IR may be supplied independently of analysis. Check inline edges,
    // including those hidden behind a nominal field or enum payload.
    fn valid(
        types: &[TypeDef],
        ty: &Type,
        active: &mut HashSet<u32>,
        done: &mut HashSet<u32>,
    ) -> bool {
        let id = match ty {
            Type::Struct(id) | Type::Enum(id) => id.0,
            Type::Array { element, .. } => return valid(types, element, active, done),
            _ => return true,
        };
        let Some(def) = types.get(id as usize) else {
            return false;
        };
        if matches!(ty, Type::Struct(_)) != matches!(def.kind, TypeDefKind::Struct { .. }) {
            return false;
        }
        if done.contains(&id) {
            return true;
        }
        if !active.insert(id) {
            return false;
        }
        let ok = match &def.kind {
            TypeDefKind::Struct { fields } => {
                fields.iter().all(|f| valid(types, &f.ty, active, done))
            }
            TypeDefKind::Enum { variants } => variants
                .iter()
                .flat_map(|v| &v.payload)
                .all(|t| valid(types, t, active, done)),
        };
        active.remove(&id);
        done.insert(id);
        ok
    }
    let ty = Type::Struct(crate::TypeId(id));
    valid(types, &ty, &mut HashSet::new(), &mut HashSet::new())
        && is_tuple_owner(&IrOwnerModel(types), &ty)
}

/// Every owning sibling must independently support whole-value transfer.
/// A tuple field never grants nominal admission to its enclosing record.
pub fn is_tuple_owner<M: OwnerTypeModel>(model: &M, ty: &M::Ty) -> bool {
    fn visit<M: OwnerTypeModel>(model: &M, ty: &M::Ty, active: &mut HashSet<u32>) -> Option<bool> {
        let Some((id, fields)) = model.tuple_fields(ty) else {
            if active.is_empty() {
                return None;
            }
            if !model.owns_heap(ty) {
                return Some(false);
            }
            return match model.view(ty) {
                OwnerTyView::Struct(id) => admitted(model, id, active).then_some(true),
                OwnerTyView::String | OwnerTyView::HeapEnum | OwnerTyView::Array { .. } => {
                    Some(true)
                }
                _ => None,
            };
        };
        if !active.insert(id) {
            return None;
        }
        let mut owns = false;
        for field in fields {
            owns |= visit(model, &field, active)?;
        }
        active.remove(&id);
        Some(owns)
    }
    visit(model, ty, &mut HashSet::new()) == Some(true)
}

pub(crate) fn owns_string_aggregate(program: &Program, ty: &Type) -> bool {
    owns_string_aggregate_in(&program.types, ty)
}

fn owns_string_aggregate_in(types: &[TypeDef], ty: &Type) -> bool {
    fn owns(types: &[TypeDef], ty: &Type, visited: &mut HashSet<u32>) -> bool {
        match ty {
            Type::String | Type::List(_) | Type::Box(_) => true,
            Type::Array { element, len } => *len != 0 && owns(types, element, visited),
            Type::Struct(id) | Type::Enum(id) => {
                let Some(definition) = types.get(id.0 as usize) else {
                    return false;
                };
                if !visited.insert(id.0) {
                    return false;
                }
                let result = match &definition.kind {
                    TypeDefKind::Struct { fields } => {
                        fields.iter().any(|field| owns(types, &field.ty, visited))
                    }
                    TypeDefKind::Enum { variants } => variants
                        .iter()
                        .flat_map(|variant| &variant.payload)
                        .any(|field| owns(types, field, visited)),
                };
                visited.remove(&id.0);
                result
            }
            _ => false,
        }
    }
    matches!(ty, Type::Array { .. } | Type::Struct(_) | Type::Enum(_))
        && owns(types, ty, &mut HashSet::new())
}

pub(crate) fn owns_string_storage(program: &Program, ty: &Type) -> bool {
    matches!(ty, Type::String | Type::List(_) | Type::Box(_)) || owns_string_aggregate(program, ty)
}

/// An aggregate that holds a List somewhere inside (a List itself is a local
/// owner of its own and is tracked separately).
pub(crate) fn owns_list_aggregate(program: &Program, ty: &Type) -> bool {
    fn has(program: &Program, ty: &Type, visited: &mut HashSet<u32>) -> bool {
        match ty {
            Type::List(_) | Type::Box(_) => true,
            Type::Array { element, len } => *len != 0 && has(program, element, visited),
            Type::Struct(id) | Type::Enum(id) => {
                let Some(definition) = program.types.get(id.0 as usize) else {
                    return false;
                };
                if !visited.insert(id.0) {
                    return false;
                }
                let result = match &definition.kind {
                    TypeDefKind::Struct { fields } => {
                        fields.iter().any(|field| has(program, &field.ty, visited))
                    }
                    TypeDefKind::Enum { variants } => variants
                        .iter()
                        .flat_map(|variant| &variant.payload)
                        .any(|field| has(program, field, visited)),
                };
                visited.remove(&id.0);
                result
            }
            _ => false,
        }
    }
    matches!(ty, Type::Array { .. } | Type::Struct(_) | Type::Enum(_))
        && has(program, ty, &mut HashSet::new())
}

pub(crate) fn enum_variant_owns_string_storage(program: &Program, ty: &Type, variant: u32) -> bool {
    let Type::Enum(id) = ty else {
        return false;
    };
    program.types.get(id.0 as usize).is_some_and(|definition| {
        matches!(&definition.kind, TypeDefKind::Enum { variants }
            if variants.get(variant as usize).is_some_and(|variant|
                variant.payload.iter().any(|field| owns_string_storage(program, field))))
    })
}
