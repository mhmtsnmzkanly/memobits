use crate::program::Program;
use crate::types::{Type, TypeDef, TypeDefKind};
use std::collections::{HashMap, HashSet};

/// A view of one type for the shared transport predicate. Crates with their
/// own type representation implement [`OwnerTypeModel`] to classify types;
/// the rule and its recursion live only here.
pub enum OwnerTyView<'a, T> {
    /// An owning descriptor (String, List or Box). Its contents are not inline.
    String,
    Primitive,
    /// A tuple that owns heap storage (a String, List or Box somewhere inside).
    Heap,
    /// An enum that owns heap storage (a String, List or Box somewhere inside).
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

/// Admission for an internal whole-value move. Layout, ancestry and
/// external ABI checks remain separate. A plain sibling never contributes
/// an owner and an unsupported sibling invalidates the entire shape.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Shape {
    Plain,
    Owner,
    Unsupported,
}

struct Transport<'a, M> {
    model: &'a M,
    // All inline nominal and tuple ids share one table. Reuse answers for
    // repeated subgraphs and reject any edge back into an active definition.
    shapes: HashMap<u32, Shape>,
}

impl<'a, M: OwnerTypeModel> Transport<'a, M> {
    fn new(model: &'a M) -> Self {
        Self {
            model,
            shapes: HashMap::new(),
        }
    }

    fn nominal(&mut self, id: u32) -> Shape {
        if let Some(&shape) = self.shapes.get(&id) {
            return shape;
        }
        let Some(def) = self.model.nominal_struct(id) else {
            return Shape::Unsupported;
        };
        self.aggregate(id, &def.fields)
    }

    fn aggregate(&mut self, id: u32, fields: &[M::Ty]) -> Shape {
        if let Some(&shape) = self.shapes.get(&id) {
            return shape;
        }
        self.shapes.insert(id, Shape::Unsupported);
        let mut shape = Shape::Plain;
        for field in fields {
            match self.field(field) {
                Shape::Unsupported => return Shape::Unsupported,
                Shape::Owner => shape = Shape::Owner,
                Shape::Plain => {}
            }
        }
        // A plain Error carries its identity inline. Its field restrictions
        // and ancestor layout are checked independently by the backend.
        self.shapes.insert(id, shape);
        shape
    }

    fn field(&mut self, ty: &M::Ty) -> Shape {
        if let Some((id, fields)) = self.model.tuple_fields(ty) {
            return self.aggregate(id, &fields);
        }
        match self.model.view(ty) {
            OwnerTyView::Primitive => Shape::Plain,
            OwnerTyView::String | OwnerTyView::HeapEnum => Shape::Owner,
            OwnerTyView::Struct(id) => self.nominal(id),
            // Validate the element even for an empty array. There is no
            // live descriptor to transfer until the length is nonzero.
            OwnerTyView::Array { element, nonempty } => match self.field(element) {
                Shape::Owner if !nonempty => Shape::Plain,
                shape => shape,
            },
            // Heap tuples must expose their fields above. A descriptor
            // somewhere in an opaque aggregate is insufficient evidence.
            OwnerTyView::Heap | OwnerTyView::Other => Shape::Unsupported,
        }
    }
}

/// A nominal owner admitted for by-value internal transfer.
pub fn is_nominal_string_owner<M: OwnerTypeModel>(model: &M, id: u32) -> bool {
    Transport::new(model).nominal(id) == Shape::Owner
}

/// Every owning tuple element must independently support whole-value transfer.
pub fn is_tuple_owner<M: OwnerTypeModel>(model: &M, ty: &M::Ty) -> bool {
    model
        .tuple_fields(ty)
        .is_some_and(|(id, fields)| Transport::new(model).aggregate(id, &fields) == Shape::Owner)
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
        owns_heap_storage(self.0, ty)
    }
    fn view<'a>(&self, ty: &'a Type) -> OwnerTyView<'a, Type> {
        match ty {
            Type::String | Type::List(_) | Type::Box(_) => OwnerTyView::String,
            // Function words are erased to u64 before layout. Their
            // wrapper's separate Box field carries the environment.
            Type::Primitive(_) | Type::Function(_) | Type::EmbeddedBytes => OwnerTyView::Primitive,
            Type::Enum(_) if self.owns_heap(ty) => OwnerTyView::HeapEnum,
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
            fields: fields.iter().map(|field| field.ty.clone()).collect(),
        })
    }
}

/// Is this inline record or tuple an owner admitted for internal transfer?
pub fn is_string_owner_transport(types: &[TypeDef], ty: &Type) -> bool {
    matches!(ty, Type::Struct(_))
        && valid_inline(types, ty)
        && Transport::new(&IrOwnerModel(types)).field(ty) == Shape::Owner
}

pub(crate) fn tuple_owns_string(program: &Program, id: u32) -> bool {
    let ty = Type::Struct(crate::TypeId(id));
    valid_inline(&program.types, &ty) && is_tuple_owner(&IrOwnerModel(&program.types), &ty)
}

fn valid_inline(types: &[TypeDef], ty: &Type) -> bool {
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
    valid(types, ty, &mut HashSet::new(), &mut HashSet::new())
}

/// Whether a value has live heap storage to transfer or release. List and
/// Box are terminal descriptors, even if their elements refer to this type.
/// A tagged union owns storage when any of its variants can own storage.
pub fn owns_heap_storage(types: &[TypeDef], ty: &Type) -> bool {
    contains_storage(types, ty, true, &mut HashSet::new())
}

fn contains_storage(
    types: &[TypeDef],
    ty: &Type,
    include_strings: bool,
    visited: &mut HashSet<u32>,
) -> bool {
    match ty {
        Type::List(_) | Type::Box(_) => true,
        Type::String => include_strings,
        Type::Array { element, len } => {
            *len != 0 && contains_storage(types, element, include_strings, visited)
        }
        Type::Struct(id) | Type::Enum(id) => {
            let Some(definition) = types.get(id.0 as usize) else {
                return false;
            };
            // A reachability query only needs to inspect each definition once.
            if !visited.insert(id.0) {
                return false;
            }
            let mut has = |field| contains_storage(types, field, include_strings, visited);
            match &definition.kind {
                TypeDefKind::Struct { fields } => fields.iter().any(|field| has(&field.ty)),
                TypeDefKind::Enum { variants } => variants
                    .iter()
                    .flat_map(|variant| &variant.payload)
                    .any(has),
            }
        }
        _ => false,
    }
}

pub(crate) fn owns_string_aggregate(program: &Program, ty: &Type) -> bool {
    matches!(ty, Type::Array { .. } | Type::Struct(_) | Type::Enum(_))
        && owns_heap_storage(&program.types, ty)
}

pub(crate) fn owns_string_storage(program: &Program, ty: &Type) -> bool {
    owns_heap_storage(&program.types, ty)
}

/// A List or Box held inline in an aggregate is tracked separately from
/// direct List and Box locals.
pub(crate) fn owns_list_aggregate(program: &Program, ty: &Type) -> bool {
    matches!(ty, Type::Array { .. } | Type::Struct(_) | Type::Enum(_))
        && contains_storage(&program.types, ty, false, &mut HashSet::new())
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{CanonicalType, FieldDef, Primitive, TypeId, VariantDef};
    use memobits_diagnostics::{SourceId, Span};

    fn record(fields: Vec<Type>) -> TypeDef {
        TypeDef {
            path: CanonicalType {
                package: "test".into(),
                module: vec!["main".into()],
                name: "Record".into(),
            },
            span: Span {
                source: SourceId(0),
                start: 0,
                end: 0,
            },
            error_ancestry: None,
            entry_outcome: None,
            kind: TypeDefKind::Struct {
                fields: fields
                    .into_iter()
                    .enumerate()
                    .map(|(i, ty)| FieldDef {
                        name: i.to_string(),
                        public: true,
                        ty,
                    })
                    .collect(),
            },
        }
    }

    fn array(ty: Type, len: u32) -> Type {
        Type::Array {
            element: Box::new(ty),
            len,
        }
    }

    #[test]
    fn shared_plain_subgraphs_and_empty_arrays_contribute_no_owner() {
        let mut types = vec![record(vec![
            array(Type::String, 0),
            Type::Primitive(Primitive::U8),
        ])];
        for i in 0..32 {
            let child = Type::Struct(TypeId(i));
            types.push(record(vec![child.clone(), array(child, 1)]));
        }
        let top = Type::Struct(TypeId(32));
        assert!(!owns_heap_storage(&types, &top));
        assert!(!is_string_owner_transport(&types, &top));
        types.push(record(vec![top, Type::List(Box::new(Type::String))]));
        assert!(is_string_owner_transport(&types, &Type::Struct(TypeId(33))));
    }

    #[test]
    fn recursion_requires_a_descriptor_even_through_an_enum_or_empty_array() {
        let node = Type::Struct(TypeId(0));
        let mut types = vec![
            record(vec![Type::String, Type::Enum(TypeId(1))]),
            record(vec![]),
        ];
        for (child, accepted) in [
            (node.clone(), false),
            (array(node.clone(), 0), false),
            (Type::Box(Box::new(node.clone())), true),
            (Type::List(Box::new(node.clone())), true),
        ] {
            types[1].kind = TypeDefKind::Enum {
                variants: vec![VariantDef {
                    name: "Next".into(),
                    payload: vec![child],
                }],
            };
            assert_eq!(is_string_owner_transport(&types, &node), accepted);
        }
    }
}
