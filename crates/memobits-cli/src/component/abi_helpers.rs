//! Shared Canonical ABI layout, core Wasm type, and memory-argument helpers
//! used across component adapters.

use memobits_ir::Primitive;
use wasm_encoder::{MemArg, MemArgTarget, ValType};

pub(super) fn align_up(value: u32, align: u32) -> Option<u32> {
    value.checked_next_multiple_of(align)
}

pub(super) fn memarg(offset: u64, align: u32) -> MemArg {
    MemArg {
        offset,
        align,
        target: MemArgTarget::Memory(0),
        ordering: None,
    }
}

pub(super) fn memarg_word(offset: u64) -> MemArg {
    memarg(offset, 2)
}

pub(super) fn memarg_byte(offset: u32) -> MemArg {
    memarg(u64::from(offset), 0)
}

pub(super) fn primitive_layout(primitive: Primitive) -> (u32, u32) {
    match primitive {
        Primitive::Bool | Primitive::I8 | Primitive::U8 => (1, 1),
        Primitive::I16 | Primitive::U16 => (2, 2),
        Primitive::I32 | Primitive::U32 | Primitive::Char | Primitive::F32 => (4, 4),
        Primitive::I64 | Primitive::U64 | Primitive::F64 => (8, 8),
        Primitive::Unit => unreachable!(),
    }
}

pub(super) fn primitive_core_type(primitive: Primitive) -> ValType {
    match primitive {
        Primitive::Bool
        | Primitive::Char
        | Primitive::I8
        | Primitive::I16
        | Primitive::I32
        | Primitive::U8
        | Primitive::U16
        | Primitive::U32 => ValType::I32,
        Primitive::I64 | Primitive::U64 => ValType::I64,
        Primitive::F32 => ValType::F32,
        Primitive::F64 => ValType::F64,
        Primitive::Unit => unreachable!(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn shared_abi_helpers_compute_alignment_layouts_and_core_types() {
        assert_eq!(align_up(0, 4), Some(0));
        assert_eq!(align_up(5, 4), Some(8));
        assert_eq!(align_up(u32::MAX, 2), None);

        assert_eq!(primitive_layout(Primitive::Bool), (1, 1));
        assert_eq!(primitive_layout(Primitive::I16), (2, 2));
        assert_eq!(primitive_layout(Primitive::Char), (4, 4));
        assert_eq!(primitive_layout(Primitive::F64), (8, 8));

        assert_eq!(primitive_core_type(Primitive::U8), ValType::I32);
        assert_eq!(primitive_core_type(Primitive::I64), ValType::I64);
        assert_eq!(primitive_core_type(Primitive::F32), ValType::F32);
        assert_eq!(primitive_core_type(Primitive::F64), ValType::F64);

        let word = memarg_word(12);
        assert_eq!(word.offset, 12);
        assert_eq!(word.align, 2);
        let byte = memarg_byte(7);
        assert_eq!(byte.offset, 7);
        assert_eq!(byte.align, 0);
    }
}
