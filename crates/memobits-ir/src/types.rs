use crate::ids::{CanonicalType, TypeId};
use memobits_diagnostics::Span;

/// One declared struct field. Fields are laid out in declaration order.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct FieldDef {
    pub name: String,
    pub public: bool,
    pub ty: Type,
}

/// One enum variant: a name and its payload types, in declaration order. A
/// unit variant has an empty payload.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct VariantDef {
    pub name: String,
    pub payload: Vec<Type>,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum TypeDefKind {
    /// Fields are non-Unit primitives, structs, enums or arrays of those.
    /// By-value recursion is rejected by validation.
    Struct { fields: Vec<FieldDef> },
    /// A tagged union with at least one variant. A variant's index is its
    /// declaration position and doubles as its tag value. Payload types follow
    /// the field rules of structs, with a local borrow Option exception.
    Enum { variants: Vec<VariantDef> },
}

/// Nominal links for the compiler-known Error hierarchy.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ErrorAncestry {
    Root,
    Derived(TypeId),
}

/// Compiler-known enum templates that may be used at an application entry.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum EntryOutcome {
    Result,
    Option,
}

impl EntryOutcome {
    // The validator checks this order against the built-in templates.
    pub const SOME: u32 = 0;
    pub const NONE: u32 = 1;
    pub const OK: u32 = 0;
    pub const ERR: u32 = 1;

    pub fn variants(self) -> &'static [&'static str] {
        match self {
            Self::Result => &["Ok", "Err"],
            Self::Option => &["Some", "None"],
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct TypeDef {
    pub path: CanonicalType,
    pub span: Span,
    pub error_ancestry: Option<ErrorAncestry>,
    pub entry_outcome: Option<EntryOutcome>,
    pub kind: TypeDefKind,
}

impl TypeDef {
    pub(crate) fn is_scalar_option(&self, name: &str, payload: Primitive) -> bool {
        self.path.name == name
            && self.error_ancestry.is_none()
            && matches!(self.entry_outcome, None | Some(EntryOutcome::Option))
            && matches!(&self.kind, TypeDefKind::Enum { variants }
                if matches!(&variants[..], [some, none]
                    if some.name == "Some" && some.payload == [Type::Primitive(payload)]
                        && none.name == "None" && none.payload.is_empty()))
    }

    pub(crate) fn borrow_option_referent(&self) -> Option<&Type> {
        if !(self.path.name.starts_with("(borrow ") && self.path.name.ends_with(")?"))
            || self.error_ancestry.is_some()
            || !matches!(self.entry_outcome, None | Some(EntryOutcome::Option))
        {
            return None;
        }
        let TypeDefKind::Enum { variants } = &self.kind else {
            return None;
        };
        let [some, none] = variants.as_slice() else {
            return None;
        };
        match some.payload.as_slice() {
            [Type::Reference {
                access: Access::Borrow,
                inner,
            }] if !matches!(inner.as_ref(), Type::List(_) | Type::Box(_))
                && some.name == "Some"
                && none.name == "None"
                && none.payload.is_empty() =>
            {
                Some(inner)
            }
            _ => None,
        }
    }

    /// Whether this is the optional owned String type `string?`.
    pub fn is_string_option(&self) -> bool {
        self.option_payload() == Some(&Type::String)
    }

    pub(crate) fn option_payload(&self) -> Option<&Type> {
        if !self.path.name.ends_with('?')
            || self.error_ancestry.is_some()
            || !matches!(self.entry_outcome, None | Some(EntryOutcome::Option))
        {
            return None;
        }
        let TypeDefKind::Enum { variants } = &self.kind else {
            return None;
        };
        let [some, none] = variants.as_slice() else {
            return None;
        };
        match some.payload.as_slice() {
            [payload] if some.name == "Some" && none.name == "None" && none.payload.is_empty() => {
                Some(payload)
            }
            _ => None,
        }
    }
}

#[cfg_attr(feature = "cache", derive(serde::Serialize, serde::Deserialize))]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Primitive {
    Unit,
    Bool,
    Char,
    I8,
    I16,
    I32,
    I64,
    U8,
    U16,
    U32,
    U64,
    F32,
    F64,
}

#[cfg_attr(feature = "cache", derive(serde::Serialize, serde::Deserialize))]
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Type {
    Primitive(Primitive),
    /// Owned UTF-8 text. Its storage representation is private to the backend.
    String,
    /// Opaque pointer to a static, immutable byte descriptor in this module.
    EmbeddedBytes,
    /// Owned homogeneous list with private descriptor storage.
    List(Box<Type>),
    /// Single-owner heap box: one pointer word to a heap block that holds a
    /// value of the element type (its layout, nothing else). A box is a heap
    /// owner like a List and uses the same owner-slot instructions: `EmptyList`
    /// makes an empty (null) box, `ListPush` fills it with its one value and
    /// `ListPop` moves the value out and releases the block. `ElementAddr` on a
    /// box (or a reference to one) with the constant index 0 is the address of
    /// the value; there is no bounds check because a live box always holds one.
    Box(Box<Type>),
    Function(Signature),
    Reference {
        access: Access,
        inner: Box<Type>,
    },
    /// Fixed-length homogeneous array stored inline in its owner.
    Array {
        element: Box<Type>,
        len: u32,
    },
    /// A user-defined struct stored inline in its owner; the definition lives
    /// in `Program::types`.
    Struct(TypeId),
    /// A user-defined enum stored inline in its owner as a tag and a payload
    /// area; the definition (`TypeDefKind::Enum`) lives in `Program::types`.
    Enum(TypeId),
}

impl Type {
    /// A primitive, static handle or internal function
    /// value (an index into the function table plus an environment word).
    pub fn is_scalar(&self) -> bool {
        matches!(
            self,
            Type::Primitive(_) | Type::Function(_) | Type::EmbeddedBytes
        )
    }
}

#[cfg_attr(feature = "cache", derive(serde::Serialize, serde::Deserialize))]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Access {
    Owned,
    Borrow,
    Share,
}

#[cfg_attr(feature = "cache", derive(serde::Serialize, serde::Deserialize))]
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ParameterType {
    pub access: Access,
    pub ty: Type,
}

#[cfg_attr(feature = "cache", derive(serde::Serialize, serde::Deserialize))]
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Signature {
    pub parameters: Vec<ParameterType>,
    pub result: Box<Type>,
    /// Parameter whose borrowed String value may back a `(borrow string)?`
    /// result. The callee copies the returned view descriptor into storage
    /// owned by its caller before its frame is released.
    pub borrowed_result_source: Option<usize>,
}

pub(crate) fn is_numeric(ty: &Type) -> bool {
    matches!(
        ty,
        Type::Primitive(
            Primitive::I8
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

impl Primitive {
    pub fn integer_kind(self) -> Option<memobits_core::IntKind> {
        memobits_core::IntKind::from_name(primitive_name(self))
    }
}

pub(crate) fn primitive_name(primitive: Primitive) -> &'static str {
    match primitive {
        Primitive::I8 => "i8",
        Primitive::I16 => "i16",
        Primitive::I32 => "i32",
        Primitive::I64 => "i64",
        Primitive::U8 => "u8",
        Primitive::U16 => "u16",
        Primitive::U32 => "u32",
        Primitive::U64 => "u64",
        _ => "?",
    }
}

pub(crate) fn is_integer(ty: &Type) -> bool {
    matches!(
        ty,
        Type::Primitive(
            Primitive::I8
                | Primitive::I16
                | Primitive::I32
                | Primitive::I64
                | Primitive::U8
                | Primitive::U16
                | Primitive::U32
                | Primitive::U64
        )
    )
}

pub(crate) fn is_signed_integer(ty: &Type) -> bool {
    matches!(
        ty,
        Type::Primitive(Primitive::I8 | Primitive::I16 | Primitive::I32 | Primitive::I64)
    )
}
