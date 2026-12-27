//! Wasm32 List descriptors count elements. The backend supplies the heap ABI.
use super::descriptor::{field, ADDRESS_OFFSET as DATA_OFFSET, ALLOCATION_OFFSET, LENGTH_OFFSET};
pub use super::descriptor::{
    load_address, load_allocation, load_length, store_address, store_length, ALIGN, SIZE,
};
use wasm_encoder::{BlockType, Function, ValType};

/// Module-specific function indices and allocator layout, resolved at compile time.
#[derive(Clone, Copy)]
pub struct Heap {
    pub reserve: u32,
    pub release: u32,
    pub header_bytes: i32,
    pub max_memory_bytes: i64,
    pub load_capacity: fn(&mut Function),
}

/// Consume a descriptor address and leave the element capacity on the stack.
pub fn capacity(body: &mut Function, width: u32, scratch: u32, load_capacity: fn(&mut Function)) {
    if width == 0 {
        load_length(body);
        return;
    }
    load_allocation(body);
    body.instructions()
        .local_tee(scratch)
        .i32_eqz()
        .if_(BlockType::Result(ValType::I32))
        .i32_const(0)
        .else_()
        .local_get(scratch);
    load_capacity(body);
    if width.is_power_of_two() {
        if width != 1 {
            body.instructions()
                .i32_const(width.trailing_zeros() as i32)
                .i32_shr_u();
        }
    } else {
        body.instructions().i32_const(width as i32).i32_div_u();
    }
    body.instructions().end();
}

pub fn initialize_empty(body: &mut Function) {
    body.instructions()
        .i32_const(0)
        .i32_const(SIZE as i32)
        .memory_fill(0);
}

/// Zero the whole descriptor at the address on the stack. Used after a move or
/// a release so a later visit of the slot sees an empty List and never walks
/// elements that now belong to another owner or were already released.
pub fn clear(body: &mut Function) {
    initialize_empty(body);
}

/// Grow the list by one uninitialized element slot and return its address, or
/// zero when the reservation fails (the old owner is left intact). Growth moves
/// the existing elements bitwise into the new block and releases only the old
/// block, never the elements it held. The caller initializes the slot.
pub fn append(heap: Heap) -> Function {
    const OWNER: u32 = 0;
    const WIDTH: u32 = 1;
    const LENGTH: u32 = 2;
    const OLD: u32 = 3;
    const BLOCK: u32 = 4;
    const DATA: u32 = 5;
    const USED: u32 = 6;
    const REQUIRED: u32 = 7;
    const WIDE: u32 = 8;
    let max_bytes = heap.max_memory_bytes - i64::from(heap.header_bytes);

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
        .local_get(OWNER);
    load_allocation(&mut body);
    // Compare in u64 before narrowing. A live block's payload capacity
    // already fits max_bytes, so only growth needs a separate limit check.
    body.instructions()
        .local_tee(OLD)
        .if_(BlockType::Result(ValType::I64))
        .local_get(OLD);
    (heap.load_capacity)(&mut body);
    body.instructions()
        .i64_extend_i32_u()
        .else_()
        // Zero-width elements need a non-null address but no allocation.
        .local_get(WIDTH)
        .i32_eqz()
        .if_(BlockType::Empty)
        .local_get(LENGTH)
        .i32_const(-1)
        .i32_eq();
    failure_if(&mut body);
    body.instructions()
        .local_get(OWNER)
        .i32_const(heap.header_bytes)
        .i32_store(field(DATA_OFFSET))
        .end()
        .i64_const(0)
        .end()
        .i64_le_u()
        .if_(BlockType::Result(ValType::I32))
        .local_get(OWNER)
        .i32_load(field(DATA_OFFSET))
        .else_()
        .local_get(WIDE)
        .i64_const(max_bytes)
        .i64_gt_u();
    failure_if(&mut body);
    body.instructions()
        .local_get(WIDE)
        .i32_wrap_i64()
        .local_tee(REQUIRED)
        .local_get(WIDTH)
        .i32_sub()
        .local_set(USED);

    // Double the required size when it fits. Retry the exact request if
    // the larger reservation would exceed the current memory limit.
    body.instructions()
        .local_get(WIDE)
        .i64_const(2)
        .i64_mul()
        .local_tee(WIDE)
        .i64_const(max_bytes)
        .i64_le_u()
        .if_(BlockType::Empty)
        .local_get(WIDE)
        .i32_wrap_i64()
        .call(heap.reserve)
        .local_set(BLOCK)
        .end()
        .local_get(BLOCK)
        .i32_eqz()
        .if_(BlockType::Empty)
        .local_get(REQUIRED)
        .call(heap.reserve)
        .local_set(BLOCK)
        .end()
        .local_get(BLOCK)
        .i32_eqz();
    failure_if(&mut body);
    body.instructions()
        .local_get(BLOCK)
        .i32_const(heap.header_bytes)
        .i32_add()
        .local_set(DATA)
        .local_get(USED)
        .if_(BlockType::Empty)
        .local_get(DATA)
        .local_get(OWNER)
        .i32_load(field(DATA_OFFSET))
        .local_get(USED)
        .memory_copy(0, 0)
        .end()
        .local_get(OWNER)
        .local_get(DATA)
        .i32_store(field(DATA_OFFSET))
        .local_get(OWNER)
        .local_get(BLOCK)
        .i32_store(field(ALLOCATION_OFFSET))
        .local_get(OLD)
        .local_get(BLOCK)
        .i32_ne()
        .if_(BlockType::Empty)
        .local_get(OLD)
        .call(heap.release)
        .end()
        .local_get(DATA)
        .end()
        .local_get(OWNER)
        .local_get(LENGTH)
        .i32_const(1)
        .i32_add()
        .i32_store(field(LENGTH_OFFSET))
        // Both paths proved the new extent fits a Wasm32 block.
        .local_get(LENGTH)
        .local_get(WIDTH)
        .i32_mul()
        .i32_add()
        .end();
    body
}

pub fn reserve(heap: Heap) -> Function {
    reserve_with_tail_growth(heap, |_, _, _, _| {})
}

/// Reserve with an optional backend-specific in-place tail extension.
pub fn reserve_with_tail_growth(
    heap: Heap,
    extend_tail: fn(&mut Function, u32, u32, u32),
) -> Function {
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
    let max_bytes = heap.max_memory_bytes - i64::from(heap.header_bytes);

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
        // A zero-width element still consumes one descriptor count.
        .local_tee(WIDE)
        .i64_const(i64::from(u32::MAX))
        .i64_gt_u();
    failure_if(&mut body);
    body.instructions()
        .local_get(WIDE)
        .local_get(WIDTH)
        .i64_extend_i32_u()
        .i64_mul()
        .local_tee(WIDE)
        .i64_const(max_bytes)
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
    (heap.load_capacity)(&mut body);
    body.instructions()
        .end()
        .local_get(REQUIRED)
        .i32_ge_u()
        .if_(BlockType::Empty)
        .i32_const(1)
        .return_()
        .end();
    extend_tail(&mut body, OLD, REQUIRED, WIDE);
    body.instructions()
        .local_get(REQUIRED)
        .call(heap.reserve)
        .local_tee(BLOCK)
        .i32_eqz();
    failure_if(&mut body);
    body.instructions()
        .local_get(BLOCK)
        .i32_const(heap.header_bytes)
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
        .call(heap.release)
        .end()
        .end()
        .i32_const(1)
        .end();
    body
}

pub fn shrink(heap: Heap) -> Function {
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
        .call(heap.release)
        .i32_const(1)
        .return_()
        .end()
        .local_get(LENGTH)
        .local_get(WIDTH)
        .i32_mul()
        .local_tee(REQUIRED)
        .local_get(OLD);
    (heap.load_capacity)(&mut body);
    body.instructions()
        .i32_ge_u()
        .if_(BlockType::Empty)
        .i32_const(1)
        .return_()
        .end()
        .local_get(REQUIRED)
        .call(heap.reserve)
        .local_tee(BLOCK)
        .i32_eqz();
    failure_if(&mut body);
    body.instructions()
        .local_get(BLOCK)
        .local_get(OLD)
        .i32_ne()
        .if_(BlockType::Empty)
        .local_get(BLOCK)
        .i32_const(heap.header_bytes)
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
        .call(heap.release)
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
