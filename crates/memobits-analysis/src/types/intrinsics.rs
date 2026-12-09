//! Canonical compiler intrinsic identities, contracts, and lookup helpers.

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum IntrinsicId {
    Assert,
    Drop,
    Replace,
    Swap,
    Unbox,
    BoxNew,
    CharFromU32,
}

#[allow(dead_code)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct IntrinsicSpec {
    pub id: IntrinsicId,
    pub name: &'static str,
    pub min_arity: usize,
    pub max_arity: usize,
    pub requires_alloc: bool,
    pub may_trap: bool,
}

#[allow(dead_code)]
pub(crate) const INTRINSICS: &[IntrinsicSpec] = &[
    IntrinsicSpec {
        id: IntrinsicId::Assert,
        name: "assert",
        min_arity: 1,
        max_arity: 1,
        requires_alloc: false,
        may_trap: true,
    },
    IntrinsicSpec {
        id: IntrinsicId::Drop,
        name: "drop",
        min_arity: 1,
        max_arity: 1,
        requires_alloc: false,
        may_trap: false,
    },
    IntrinsicSpec {
        id: IntrinsicId::Replace,
        name: "replace",
        min_arity: 2,
        max_arity: 2,
        requires_alloc: false,
        may_trap: false,
    },
    IntrinsicSpec {
        id: IntrinsicId::Swap,
        name: "swap",
        min_arity: 2,
        max_arity: 2,
        requires_alloc: false,
        may_trap: false,
    },
    IntrinsicSpec {
        id: IntrinsicId::Unbox,
        name: "unbox",
        min_arity: 1,
        max_arity: 1,
        requires_alloc: true,
        may_trap: false,
    },
    IntrinsicSpec {
        id: IntrinsicId::BoxNew,
        name: "Box",
        min_arity: 1,
        max_arity: 1,
        requires_alloc: true,
        may_trap: false,
    },
    IntrinsicSpec {
        id: IntrinsicId::CharFromU32,
        name: "char::from_u32",
        min_arity: 1,
        max_arity: 1,
        requires_alloc: false,
        may_trap: false,
    },
];

#[allow(dead_code)]
pub(crate) fn spec(id: IntrinsicId) -> &'static IntrinsicSpec {
    &INTRINSICS[id as usize]
}

pub(crate) fn lookup_unqualified(name: &str) -> Option<IntrinsicId> {
    match name {
        "assert" => Some(IntrinsicId::Assert),
        "drop" => Some(IntrinsicId::Drop),
        "replace" => Some(IntrinsicId::Replace),
        "swap" => Some(IntrinsicId::Swap),
        "unbox" => Some(IntrinsicId::Unbox),
        _ => None,
    }
}

pub(crate) fn lookup_associated(ty: &str, name: &str) -> Option<IntrinsicId> {
    match (ty, name) {
        ("char", "from_u32") => Some(IntrinsicId::CharFromU32),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn intrinsic_registry_is_consistent_and_complete() {
        let all = [
            IntrinsicId::Assert,
            IntrinsicId::Drop,
            IntrinsicId::Replace,
            IntrinsicId::Swap,
            IntrinsicId::Unbox,
            IntrinsicId::BoxNew,
            IntrinsicId::CharFromU32,
        ];
        assert_eq!(INTRINSICS.len(), all.len());
        for id in all {
            assert_eq!(spec(id).id, id);
        }
        assert_eq!(lookup_unqualified("assert"), Some(IntrinsicId::Assert));
        assert_eq!(lookup_unqualified("drop"), Some(IntrinsicId::Drop));
        assert_eq!(lookup_unqualified("replace"), Some(IntrinsicId::Replace));
        assert_eq!(lookup_unqualified("swap"), Some(IntrinsicId::Swap));
        assert_eq!(lookup_unqualified("unbox"), Some(IntrinsicId::Unbox));
        assert_eq!(lookup_unqualified("Box"), None);
        assert_eq!(lookup_unqualified("user_fn"), None);

        for (ty, name) in memobits_syntax::BUILTIN_ASSOCIATED_FUNCTIONS {
            assert!(lookup_associated(ty, name).is_some());
        }
    }
}
