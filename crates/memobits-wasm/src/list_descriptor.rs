//! Private Wasm32 descriptor for whole List owners.

use super::{memory, memory_arg, string_heap, Primitive};
use wasm_encoder::{BlockType, Function, Instruction, MemArg, ValType};

pub(super) const ALIGN: u32 = 4;
// Reserve a data address, element count, and allocation handle.
pub(super) const SIZE: u32 = 12;
const DATA_OFFSET: u64 = 0;
const LENGTH_OFFSET: u64 = 4;
const ALLOCATION_OFFSET: u64 = 8;

pub(super) fn initialize_empty(body: &mut Function) {
    body.instructions()
        .i32_const(0)
        .i32_const(SIZE as i32)
        .memory_fill(0);
}

pub(super) fn load_address(body: &mut Function) {
    body.instruction(&Instruction::I32Load(field(DATA_OFFSET)));
}

pub(super) fn store_address(body: &mut Function) {
    body.instruction(&Instruction::I32Store(field(DATA_OFFSET)));
}

pub(super) fn load_length(body: &mut Function) {
    body.instruction(&Instruction::I32Load(field(LENGTH_OFFSET)));
}

pub(super) fn store_length(body: &mut Function) {
    body.instruction(&Instruction::I32Store(field(LENGTH_OFFSET)));
}

pub(super) fn load_allocation(body: &mut Function) {
    body.instruction(&Instruction::I32Load(field(ALLOCATION_OFFSET)));
}

/// Zero the whole descriptor at the address on the stack. Used after a move or
/// a release so a later visit of the slot sees an empty List and never walks
/// elements that now belong to another owner or were already released.
pub(super) fn clear(body: &mut Function) {
    initialize_empty(body);
}

fn field(offset: u64) -> MemArg {
    MemArg {
        offset,
        ..memory_arg(Primitive::U32)
    }
}

/// Grow the list by one uninitialized element slot and return its address, or
/// zero when the reservation fails (the old owner is left intact). Growth moves
/// the existing elements bitwise into the new block and releases only the old
/// block, never the elements it held. The caller initializes the slot.
pub(super) fn append(reserve: u32, release: u32) -> Function {
    const OWNER: u32 = 0;
    const WIDTH: u32 = 1;
    const LENGTH: u32 = 2;
    const OLD: u32 = 3;
    const BLOCK: u32 = 4;
    const DATA: u32 = 5;
    const USED: u32 = 6;
    const REQUIRED: u32 = 7;
    const WIDE: u32 = 8;
    const MAX_BYTES: i64 =
        (memory::MAX_PAGES * memory::PAGE_BYTES) as i64 - string_heap::HEADER_BYTES as i64;

    let mut body = Function::new([(6, ValType::I32), (1, ValType::I64)]);
    body.instructions().local_get(OWNER);
    load_length(&mut body);
    body.instructions()
        .local_tee(LENGTH)
        .i64_extend_i32_u()
        .i64_const(1)
        .i64_add()
        .local_get(WIDTH)
        .i64_extend_i32_u()
        .i64_mul()
        .local_tee(WIDE)
        .i64_const(MAX_BYTES)
        .i64_gt_u();
    failure_if(&mut body);
    body.instructions()
        .local_get(WIDE)
        .i32_wrap_i64()
        .local_tee(REQUIRED)
        .local_get(WIDTH)
        .i32_sub()
        .local_set(USED)
        .local_get(OWNER);
    load_allocation(&mut body);
    body.instructions()
        .local_tee(OLD)
        .local_tee(BLOCK)
        .i32_eqz()
        .if_(BlockType::Result(ValType::I32))
        .i32_const(0)
        .else_()
        .local_get(OLD);
    string_heap::load_capacity(&mut body);
    body.instructions()
        .end()
        .local_get(REQUIRED)
        .i32_lt_u()
        .if_(BlockType::Empty);

    // Double the required size when it fits. Retry the exact request if
    // the larger reservation would exceed the current memory limit.
    body.instructions()
        .i32_const(0)
        .local_set(BLOCK)
        .local_get(WIDE)
        .i64_const(2)
        .i64_mul()
        .local_tee(WIDE)
        .i64_const(MAX_BYTES)
        .i64_le_u()
        .if_(BlockType::Empty)
        .local_get(WIDE)
        .i32_wrap_i64()
        .call(reserve)
        .local_set(BLOCK)
        .end()
        .local_get(BLOCK)
        .i32_eqz()
        .if_(BlockType::Empty)
        .local_get(REQUIRED)
        .call(reserve)
        .local_set(BLOCK)
        .end()
        .local_get(BLOCK)
        .i32_eqz();
    failure_if(&mut body);
    body.instructions()
        .local_get(USED)
        .if_(BlockType::Empty)
        .local_get(BLOCK)
        .i32_const(string_heap::HEADER_BYTES)
        .i32_add()
        .local_get(OWNER)
        .i32_load(field(DATA_OFFSET))
        .local_get(USED)
        .memory_copy(0, 0)
        .end()
        .end();

    body.instructions()
        .local_get(BLOCK)
        .i32_const(string_heap::HEADER_BYTES)
        .i32_add()
        .local_set(DATA);
    body.instructions()
        .local_get(OWNER)
        .local_get(DATA)
        .i32_store(field(DATA_OFFSET))
        .local_get(OWNER)
        .local_get(BLOCK)
        .i32_store(field(ALLOCATION_OFFSET))
        .local_get(OWNER)
        .local_get(LENGTH)
        .i32_const(1)
        .i32_add()
        .i32_store(field(LENGTH_OFFSET))
        .local_get(OLD)
        .local_get(BLOCK)
        .i32_ne()
        .if_(BlockType::Empty)
        .local_get(OLD)
        .call(release)
        .end()
        .local_get(DATA)
        .local_get(USED)
        .i32_add()
        .end();
    body
}

pub(super) fn reserve(reserve: u32, release: u32) -> Function {
    const OWNER: u32 = 0;
    const WIDTH: u32 = 1;
    const ADDITIONAL: u32 = 2;
    const LENGTH: u32 = 3;
    const OLD: u32 = 4;
    const BLOCK: u32 = 5;
    const DATA: u32 = 6;
    const USED: u32 = 7;
    const REQUIRED: u32 = 8;
    const WIDE: u32 = 9;
    const MAX_BYTES: i64 =
        (memory::MAX_PAGES * memory::PAGE_BYTES) as i64 - string_heap::HEADER_BYTES as i64;

    let mut body = Function::new([(6, ValType::I32), (1, ValType::I64)]);
    body.instructions()
        .local_get(ADDITIONAL)
        .i32_eqz()
        .if_(BlockType::Empty)
        .i32_const(1)
        .return_()
        .end();
    body.instructions().local_get(OWNER);
    load_length(&mut body);
    body.instructions()
        .local_tee(LENGTH)
        .i64_extend_i32_u()
        .local_get(ADDITIONAL)
        .i64_extend_i32_u()
        .i64_add()
        .local_get(WIDTH)
        .i64_extend_i32_u()
        .i64_mul()
        .local_tee(WIDE)
        .i64_const(MAX_BYTES)
        .i64_gt_u();
    failure_if(&mut body);
    body.instructions()
        .local_get(WIDE)
        .i32_wrap_i64()
        .local_tee(REQUIRED)
        .i32_eqz()
        .if_(BlockType::Empty)
        .i32_const(1)
        .return_()
        .end()
        .local_get(LENGTH)
        .local_get(WIDTH)
        .i32_mul()
        .local_set(USED)
        .local_get(OWNER);
    load_allocation(&mut body);
    body.instructions()
        .local_tee(OLD)
        .i32_eqz()
        .if_(BlockType::Result(ValType::I32))
        .i32_const(0)
        .else_()
        .local_get(OLD);
    string_heap::load_capacity(&mut body);
    body.instructions()
        .end()
        .local_get(REQUIRED)
        .i32_ge_u()
        .if_(BlockType::Empty)
        .i32_const(1)
        .return_()
        .end();
    body.instructions()
        .local_get(REQUIRED)
        .call(reserve)
        .local_tee(BLOCK)
        .i32_eqz();
    failure_if(&mut body);
    body.instructions()
        .local_get(BLOCK)
        .i32_const(string_heap::HEADER_BYTES)
        .i32_add()
        .local_set(DATA)
        .local_get(USED)
        .if_(BlockType::Empty)
        .local_get(DATA)
        .local_get(OWNER)
        .i32_load(field(DATA_OFFSET))
        .local_get(USED)
        .memory_copy(0, 0)
        .end();
    body.instructions()
        .local_get(OWNER)
        .local_get(DATA)
        .i32_store(field(DATA_OFFSET))
        .local_get(OWNER)
        .local_get(BLOCK)
        .i32_store(field(ALLOCATION_OFFSET))
        .local_get(OLD)
        .if_(BlockType::Empty)
        .local_get(OLD)
        .local_get(BLOCK)
        .i32_ne()
        .if_(BlockType::Empty)
        .local_get(OLD)
        .call(release)
        .end()
        .end()
        .i32_const(1)
        .end();
    body
}

pub(super) fn shrink(reserve: u32, release: u32) -> Function {
    const OWNER: u32 = 0;
    const WIDTH: u32 = 1;
    const LENGTH: u32 = 2;
    const OLD: u32 = 3;
    const BLOCK: u32 = 4;
    const DATA: u32 = 5;
    const REQUIRED: u32 = 6;

    let mut body = Function::new([(5, ValType::I32)]);
    body.instructions().local_get(OWNER);
    load_allocation(&mut body);
    body.instructions()
        .local_tee(OLD)
        .i32_eqz()
        .if_(BlockType::Empty)
        .i32_const(1)
        .return_()
        .end()
        .local_get(OWNER);
    load_length(&mut body);
    body.instructions()
        .local_tee(LENGTH)
        .i32_eqz()
        .if_(BlockType::Empty)
        .local_get(OWNER)
        .i32_const(0)
        .i32_store(field(DATA_OFFSET))
        .local_get(OWNER)
        .i32_const(0)
        .i32_store(field(ALLOCATION_OFFSET))
        .local_get(OLD)
        .call(release)
        .i32_const(1)
        .return_()
        .end()
        .local_get(LENGTH)
        .local_get(WIDTH)
        .i32_mul()
        .local_tee(REQUIRED)
        .local_get(OLD);
    string_heap::load_capacity(&mut body);
    body.instructions()
        .i32_ge_u()
        .if_(BlockType::Empty)
        .i32_const(1)
        .return_()
        .end()
        .local_get(REQUIRED)
        .call(reserve)
        .local_tee(BLOCK)
        .i32_eqz();
    failure_if(&mut body);
    body.instructions()
        .local_get(BLOCK)
        .local_get(OLD)
        .i32_ne()
        .if_(BlockType::Empty)
        .local_get(BLOCK)
        .i32_const(string_heap::HEADER_BYTES)
        .i32_add()
        .local_tee(DATA)
        .local_get(OWNER)
        .i32_load(field(DATA_OFFSET))
        .local_get(REQUIRED)
        .memory_copy(0, 0)
        .local_get(OWNER)
        .local_get(DATA)
        .i32_store(field(DATA_OFFSET))
        .local_get(OWNER)
        .local_get(BLOCK)
        .i32_store(field(ALLOCATION_OFFSET))
        .local_get(OLD)
        .call(release)
        .end()
        .i32_const(1)
        .end();
    body
}

fn failure_if(body: &mut Function) {
    body.instructions()
        .if_(BlockType::Empty)
        .i32_const(0)
        .return_()
        .end();
}
