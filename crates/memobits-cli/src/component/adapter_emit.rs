//! Core Wasm emission helpers shared by the component adapters: allocation
//! through the guest's reserve/release imports, the header-based
//! `cabi_realloc` body, and typed primitive loads and stores.
//!
//! Every adapter module imports the guest entry at function index 0, the
//! release hook at index 1 and the reserve hook at index 2, and a reserved
//! block keeps an 8-byte header in front of the payload.

use memobits_ir::Primitive;
use wasm_encoder::{BlockType, Function as WasmFunction, Instruction as I, MemArg, ValType};

use super::abi_helpers::memarg_byte;

/// Function index of the imported guest release hook.
pub(super) const RELEASE_IMPORT: u32 = 1;
/// Function index of the imported guest reserve hook.
pub(super) const RESERVE_IMPORT: u32 = 2;
/// Bytes in front of the payload of a reserved block.
pub(super) const HEADER_BYTES: i32 = 8;

/// Reserve `bytes` into `local`, trapping when the guest refuses.
pub(super) fn reserve(body: &mut WasmFunction, local: u32, bytes: i32) {
    body.instructions()
        .i32_const(bytes)
        .call(RESERVE_IMPORT)
        .local_tee(local)
        .i32_eqz()
        .if_(BlockType::Empty)
        .unreachable()
        .end();
}

/// `cabi_realloc(old_ptr, old_size, align, new_size)` over header blocks.
/// Alignments above `max_align` trap; a zero new size releases the old
/// block and returns 0.
pub(super) fn header_realloc_body(max_align: i32) -> WasmFunction {
    const OLD_PTR: u32 = 0;
    const OLD_SIZE: u32 = 1;
    const ALIGN: u32 = 2;
    const NEW_SIZE: u32 = 3;
    const BLOCK: u32 = 4;
    const NEW_PTR: u32 = 5;
    const COPY_LEN: u32 = 6;
    let mut body = WasmFunction::new([(3, ValType::I32)]);
    body.instructions()
        .local_get(ALIGN)
        .i32_eqz()
        .local_get(ALIGN)
        .i32_const(max_align)
        .i32_gt_u()
        .i32_or()
        .if_(BlockType::Empty)
        .unreachable()
        .end();
    body.instructions()
        .local_get(NEW_SIZE)
        .i32_eqz()
        .if_(BlockType::Result(ValType::I32))
        .local_get(OLD_PTR)
        .if_(BlockType::Empty)
        .local_get(OLD_PTR)
        .i32_const(HEADER_BYTES)
        .i32_sub()
        .call(RELEASE_IMPORT)
        .end()
        .i32_const(0)
        .else_()
        .local_get(NEW_SIZE)
        .call(RESERVE_IMPORT)
        .local_tee(BLOCK)
        .i32_eqz()
        .if_(BlockType::Empty)
        .unreachable()
        .end()
        .local_get(BLOCK)
        .i32_const(HEADER_BYTES)
        .i32_add()
        .local_set(NEW_PTR)
        .local_get(OLD_SIZE)
        .local_get(NEW_SIZE)
        .i32_lt_u()
        .if_(BlockType::Result(ValType::I32))
        .local_get(OLD_SIZE)
        .else_()
        .local_get(NEW_SIZE)
        .end()
        .local_set(COPY_LEN)
        .local_get(OLD_PTR)
        .i32_eqz()
        .if_(BlockType::Empty)
        .else_()
        .local_get(NEW_PTR)
        .local_get(OLD_PTR)
        .local_get(COPY_LEN)
        .memory_copy(0, 0)
        .local_get(OLD_PTR)
        .i32_const(HEADER_BYTES)
        .i32_sub()
        .call(RELEASE_IMPORT)
        .end()
        .local_get(NEW_PTR)
        .end()
        .end();
    body
}

fn aligned(offset: u32, align: u32) -> MemArg {
    MemArg {
        align,
        ..memarg_byte(offset)
    }
}

/// Store the primitive on the stack at `address + offset` with its natural
/// alignment hint.
pub(super) fn store_primitive(body: &mut WasmFunction, primitive: Primitive, offset: u32) {
    match primitive {
        Primitive::Bool | Primitive::I8 | Primitive::U8 => {
            body.instruction(&I::I32Store8(aligned(offset, 0)))
        }
        Primitive::I16 | Primitive::U16 => body.instruction(&I::I32Store16(aligned(offset, 1))),
        Primitive::I32 | Primitive::U32 | Primitive::Char => {
            body.instruction(&I::I32Store(aligned(offset, 2)))
        }
        Primitive::I64 | Primitive::U64 => body.instruction(&I::I64Store(aligned(offset, 3))),
        Primitive::F32 => body.instruction(&I::F32Store(aligned(offset, 2))),
        Primitive::F64 => body.instruction(&I::F64Store(aligned(offset, 3))),
        Primitive::Unit => unreachable!(),
    };
}

/// Load the primitive at `address + offset`, sign- or zero-extending narrow
/// integers according to the primitive.
pub(super) fn load_primitive(body: &mut WasmFunction, primitive: Primitive, offset: u32) {
    match primitive {
        Primitive::Bool | Primitive::U8 => body.instruction(&I::I32Load8U(aligned(offset, 0))),
        Primitive::I8 => body.instruction(&I::I32Load8S(aligned(offset, 0))),
        Primitive::I16 => body.instruction(&I::I32Load16S(aligned(offset, 1))),
        Primitive::U16 => body.instruction(&I::I32Load16U(aligned(offset, 1))),
        Primitive::I32 | Primitive::U32 | Primitive::Char => {
            body.instruction(&I::I32Load(aligned(offset, 2)))
        }
        Primitive::I64 | Primitive::U64 => body.instruction(&I::I64Load(aligned(offset, 3))),
        Primitive::F32 => body.instruction(&I::F32Load(aligned(offset, 2))),
        Primitive::F64 => body.instruction(&I::F64Load(aligned(offset, 3))),
        Primitive::Unit => unreachable!(),
    };
}
