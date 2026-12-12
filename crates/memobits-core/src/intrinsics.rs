//! Canonical compiler intrinsic identities, contracts, and lookup helpers.

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum IntrinsicId {
    Assert,
    Drop,
    Replace,
    Swap,
    Unbox,
    BoxNew,
    CharFromU32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct IntrinsicSpec {
    pub id: IntrinsicId,
    pub name: &'static str,
    pub min_arity: usize,
    pub max_arity: usize,
    pub requires_alloc: bool,
    pub may_trap: bool,
}

pub const BUILTIN_ASSOCIATED_FUNCTIONS: &[(&str, &str)] = &[("char", "from_u32")];

pub const INTRINSICS: &[IntrinsicSpec] = &[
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
        requires_alloc: false,
        may_trap: false,
    },
    IntrinsicSpec {
        id: IntrinsicId::BoxNew,
        name: "Box",
        min_arity: 1,
        max_arity: 1,
        requires_alloc: false,
        may_trap: true,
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

pub fn spec(id: IntrinsicId) -> &'static IntrinsicSpec {
    &INTRINSICS[id as usize]
}

pub fn lookup_unqualified(name: &str) -> Option<IntrinsicId> {
    INTRINSICS
        .iter()
        .find(|entry| {
            entry.name == name
                && !matches!(entry.id, IntrinsicId::BoxNew | IntrinsicId::CharFromU32)
        })
        .map(|entry| entry.id)
}

pub fn lookup_associated(ty: &str, name: &str) -> Option<IntrinsicId> {
    INTRINSICS
        .iter()
        .find(|entry| entry.name.split_once("::") == Some((ty, name)))
        .map(|entry| entry.id)
}

/// Emit a validity predicate over an already evaluated operand. The caller
/// owns the option tag and payload layout. Reading the same local twice
/// must never re-evaluate the source expression.
#[cfg(feature = "wasm-encoder")]
pub fn emit_char_validity(
    body: &mut wasm_encoder::Function,
    mut read: impl FnMut(&mut wasm_encoder::Function) -> Result<(), String>,
) -> Result<(), String> {
    use wasm_encoder::Instruction as I;
    read(body)?;
    body.instruction(&I::I32Const(0x10FFFF));
    body.instruction(&I::I32LeU);
    read(body)?;
    body.instruction(&I::I32Const(0xD800));
    body.instruction(&I::I32Sub);
    body.instruction(&I::I32Const(0x800));
    body.instruction(&I::I32GeU);
    body.instruction(&I::I32And);
    Ok(())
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
        assert!(!spec(IntrinsicId::BoxNew).requires_alloc);
        assert!(spec(IntrinsicId::BoxNew).may_trap);
        assert!(!spec(IntrinsicId::Unbox).requires_alloc);

        for entry in INTRINSICS {
            if let Some(path) = entry.name.split_once("::") {
                assert!(BUILTIN_ASSOCIATED_FUNCTIONS.contains(&path));
            }
        }
        for (ty, name) in BUILTIN_ASSOCIATED_FUNCTIONS {
            assert!(lookup_associated(ty, name).is_some());
        }
    }
}
