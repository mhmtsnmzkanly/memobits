//! Built-in String calls. The compiler retains loans and result layout.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StringMethod {
    Len,
    Boundary,
    ByteAt,
    ScalarAt,
    NextScalar,
    Slice,
    Concat,
    StartsWith,
    EndsWith,
    Find,
    SplitNext,
    View,
}

impl StringMethod {
    pub fn resolve(name: &str) -> Option<Self> {
        use StringMethod::*;
        Some(match name {
            "len" => Len,
            "is_char_boundary" => Boundary,
            "byte_at" => ByteAt,
            "scalar_at" => ScalarAt,
            "next_scalar" => NextScalar,
            "slice" => Slice,
            "concat" => Concat,
            "starts_with" => StartsWith,
            "ends_with" => EndsWith,
            "find" => Find,
            "split_next" => SplitNext,
            "view" => View,
            _ => return None,
        })
    }

    pub fn arity(self) -> usize {
        use StringMethod::*;
        match self {
            Len => 0,
            Slice | SplitNext | View => 2,
            Boundary | ByteAt | ScalarAt | NextScalar | Concat | StartsWith | EndsWith | Find => 1,
        }
    }

    pub fn requires_alloc(self) -> bool {
        matches!(self, Self::Slice | Self::Concat)
    }

    pub fn searches(self) -> bool {
        matches!(
            self,
            Self::StartsWith | Self::EndsWith | Self::Find | Self::SplitNext
        )
    }

    pub fn accepts_string(self) -> bool {
        self.searches() || self == Self::Concat
    }
}
