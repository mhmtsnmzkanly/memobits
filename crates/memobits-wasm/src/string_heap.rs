//! Private allocator shared by String, List and Box.

use super::{memory, memory_arg, string_descriptor, Primitive};
use wasm_encoder::{BlockType, Function, Instruction as I, MemArg, ValType};

pub(super) const CURSOR_GLOBAL: u32 = 3;
pub(super) const FREE_GLOBAL: u32 = 4;
pub(super) const BLOCK_ALIGN: u32 = 4;
const CAPACITY_OFFSET: u64 = 0;
pub(super) const NEXT_OFFSET: u64 = 4;
pub(super) const HEADER_BYTES: i32 = 8;

const LEN: u32 = 0;
const BLOCK: u32 = 1;
const PREVIOUS: u32 = 2;
const PAGES: u32 = 3;
const END: u32 = 4;

/// Largest capacity served from the size-class table. Larger blocks live on
/// one exact-size list (`FREE_GLOBAL`) searched first-fit.
const CLASS_LIMIT: i32 = 1 << 16;
/// Classes: 8 four-byte steps up to 32 bytes, then four classes per octave.
const CLASS_COUNT: u32 = 52;
/// Static table: a 64-bit non-empty-class bitmap, then one head per class.
pub(super) const TABLE_BYTES: u32 = 8 + 4 * CLASS_COUNT;
const HEADS_OFFSET: i32 = 8;

const SIZE: u32 = 5;
const CLASS: u32 = 6;
const SHIFT: u32 = 7;

/// Compute the class of a request or a released capacity. Release only
/// needs the index. All boundaries are multiples of four, so classifying
/// the last requested byte directly avoids a preliminary alignment pass.
fn emit_class(body: &mut Function, len: u32, size: Option<u32>, class: u32, shift: u32) {
    body.instructions().local_get(len);
    if size.is_some() {
        // A zero-byte request still occupies the first class. Every released
        // block already has positive capacity.
        body.instructions().local_get(len).i32_eqz().i32_add();
    }
    body.instructions()
        .i32_const(1)
        .i32_sub()
        .local_tee(class)
        .i32_const(32)
        .i32_lt_u()
        .if_(BlockType::Empty)
        .local_get(class)
        .i32_const(2)
        .i32_shr_u();
    if let Some(size) = size {
        body.instructions()
            .local_tee(class)
            .i32_const(1)
            .i32_add()
            .i32_const(2)
            .i32_shl()
            .local_set(size);
    } else {
        body.instructions().local_set(class);
    }
    // For larger sizes q = last >> shift is in 4..=7. The first
    // octave starts at index 8 with shift 3, so index = 4*(shift-2)+q.
    body.instructions()
        .else_()
        .local_get(class)
        .i32_const(29)
        .local_get(class)
        .i32_clz()
        .i32_sub()
        .local_tee(shift)
        .i32_shr_u();
    if let Some(size) = size {
        body.instructions()
            .local_tee(class)
            .i32_const(1)
            .i32_add()
            .local_get(shift)
            .i32_shl()
            .local_set(size);
    } else {
        body.instructions().local_set(class);
    }
    body.instructions()
        .local_get(shift)
        .i32_const(2)
        .i32_sub()
        .i32_const(2)
        .i32_shl()
        .local_get(class)
        .i32_add()
        .local_set(class)
        .end();
}

fn bitmap_arg() -> MemArg {
    MemArg {
        offset: 0,
        align: 2,
        target: wasm_encoder::MemArgTarget::Memory(0),
        ordering: None,
    }
}

/// Reserve a block by byte capacity. Return zero on failure without
/// changing the heap cursor or free lists. Small requests round up to a size
/// class and pop the smallest non-empty class that fits; large requests search
/// the exact-size list first-fit.
pub(super) fn reserve(table: u32, fixed: bool) -> Function {
    // Locals: 0 len, 1 block, 2 previous, 3 pages, 4 end (i64), 5 size,
    // 6 class, 7 shift (reused as the class-head slot address).
    let mut body = Function::new([(3, ValType::I32), (1, ValType::I64), (3, ValType::I32)]);
    body.instructions()
        .local_get(LEN)
        .i32_const(CLASS_LIMIT)
        .i32_gt_u()
        .if_(BlockType::Empty);
    // Large: search without changing the list. Every linked block came from
    // this allocator and has an aligned header in already committed memory.
    body.instructions()
        .global_get(FREE_GLOBAL)
        .local_set(BLOCK)
        .block(BlockType::Empty)
        .loop_(BlockType::Empty)
        .local_get(BLOCK)
        .i32_eqz()
        .br_if(1)
        .local_get(BLOCK)
        .i32_load(header_field(CAPACITY_OFFSET))
        .local_get(LEN)
        .i32_ge_u()
        .br_if(1)
        .local_get(BLOCK)
        .local_tee(PREVIOUS)
        .i32_load(header_field(NEXT_OFFSET))
        .local_set(BLOCK)
        .br(0)
        .end()
        .end();
    body.instruction(&I::Else);

    // Small: first non-empty class at or above the request's class.
    emit_class(&mut body, LEN, Some(SIZE), CLASS, SHIFT);
    body.instructions()
        .i32_const(table as i32)
        .i64_load(bitmap_arg())
        .i64_const(-1)
        .local_get(CLASS)
        .i64_extend_i32_u()
        .i64_shl()
        .i64_and()
        .local_tee(END)
        .i64_eqz()
        .if_(BlockType::Empty)
        .local_get(SIZE)
        .local_set(LEN)
        .global_get(FREE_GLOBAL)
        .local_set(BLOCK)
        .else_()
        // The lowest set bit of the mask is the class to pop.
        .local_get(END)
        .i64_ctz()
        .i32_wrap_i64()
        .local_tee(CLASS)
        .i32_const(2)
        .i32_shl()
        .i32_const(table as i32 + HEADS_OFFSET)
        .i32_add()
        .local_tee(SHIFT)
        .local_get(SHIFT)
        .i32_load(header_field(0))
        .local_tee(BLOCK)
        .i32_load(header_field(NEXT_OFFSET))
        .local_tee(PREVIOUS)
        .i32_store(header_field(0))
        .local_get(PREVIOUS)
        .i32_eqz()
        .if_(BlockType::Empty)
        // ctz selected a set bit and no call intervened. Toggle only that
        // bit, preserving smaller classes excluded by the search mask.
        .i32_const(table as i32)
        .i32_const(table as i32)
        .i64_load(bitmap_arg())
        .i64_const(1)
        .local_get(CLASS)
        .i64_extend_i32_u()
        .i64_shl()
        .i64_xor()
        .i64_store(bitmap_arg())
        .end()
        .local_get(BLOCK)
        .return_()
        .end()
        .end();

    body.instructions().local_get(BLOCK).if_(BlockType::Empty);
    // CLASS is scratch here. Remember the old head even on a non-head match.
    body.instructions().global_get(FREE_GLOBAL).local_set(CLASS);
    unlink_block(&mut body);
    // Only round once a fitting block is known. Its aligned end lies
    // within MAX_PAGES, so even the alignment bias cannot wrap here.
    body.instructions()
        .local_get(BLOCK)
        .i32_load(header_field(CAPACITY_OFFSET))
        .local_get(LEN)
        .i32_const(BLOCK_ALIGN as i32 - 1)
        .i32_add()
        .i32_const(-(BLOCK_ALIGN as i32))
        .i32_and()
        .local_tee(SIZE)
        .i32_sub()
        .local_tee(SHIFT)
        .i32_const(CLASS_LIMIT + HEADER_BYTES)
        .i32_gt_u()
        .if_(BlockType::Empty)
        // Leave a tail only when it belongs to the large list. Small
        // classes require exact capacities and cannot hold arbitrary tails.
        .local_get(BLOCK)
        .local_get(SIZE)
        .i32_store(header_field(CAPACITY_OFFSET))
        .local_get(BLOCK)
        .local_get(SIZE)
        .i32_add()
        .i32_const(HEADER_BYTES)
        .i32_add()
        .local_set(PREVIOUS)
        // The original list bounds still cover the tail and all survivors.
        // Copy before writing the tail header: a four-byte request places
        // the new capacity word over the old head's upper bound.
        .global_get(FREE_GLOBAL)
        .if_(BlockType::Empty)
        .local_get(PREVIOUS)
        .local_get(CLASS)
        .i64_load(header_field(LOW))
        .i64_store(header_field(LOW))
        .end()
        .local_get(PREVIOUS)
        .local_get(SHIFT)
        .i32_const(HEADER_BYTES)
        .i32_sub()
        .i32_store(header_field(CAPACITY_OFFSET));
    body.instructions()
        .local_get(PREVIOUS)
        .global_get(FREE_GLOBAL)
        .i32_store(header_field(NEXT_OFFSET))
        .local_get(PREVIOUS)
        .global_set(FREE_GLOBAL);
    body.instructions().end().else_();
    extend_heap(&mut body, fixed);
    body.instruction(&I::End);
    body.instructions().local_get(BLOCK).end();
    body
}

/// Function indices assigned when the module declares its heap helpers.
#[derive(Clone, Copy, Hash)]
pub(crate) struct Helpers {
    pub release: u32,
    pub reserve: u32,
    pub copy: Option<u32>,
    pub list_push: Option<u32>,
    pub string_append: Option<u32>,
    pub list_reserve: Option<u32>,
    pub list_shrink: Option<u32>,
}

/// Allocate and copy two already validated UTF-8 ranges.
pub(super) fn copy_ranges(reserve: u32) -> Function {
    const LEFT: u32 = 0;
    const LEFT_LEN: u32 = 1;
    const RIGHT: u32 = 2;
    const RIGHT_LEN: u32 = 3;
    const DESTINATION: u32 = 4;
    const LEN: u32 = 5;
    const BLOCK: u32 = 6;
    const END: u32 = 7;
    let mut body = Function::new([(2, ValType::I32), (1, ValType::I64)]);
    body.instructions()
        .local_get(LEFT_LEN)
        .i64_extend_i32_u()
        .local_get(RIGHT_LEN)
        .i64_extend_i32_u()
        .i64_add()
        .local_tee(END)
        .i64_const((memory::MAX_PAGES * memory::PAGE_BYTES) as i64)
        .i64_gt_u();
    failure_if(&mut body);
    body.instructions()
        .local_get(END)
        .i32_wrap_i64()
        .local_tee(LEN)
        .call(reserve)
        .local_tee(BLOCK)
        .i32_eqz();
    failure_if(&mut body);

    for (address, length) in [(LEFT, LEFT_LEN), (RIGHT, RIGHT_LEN)] {
        body.instructions()
            .local_get(BLOCK)
            .i32_const(HEADER_BYTES)
            .i32_add();
        if address == RIGHT {
            body.instructions().local_get(LEFT_LEN).i32_add();
        }
        body.instructions()
            .local_get(address)
            .local_get(length)
            .memory_copy(0, 0);
    }

    body.instructions()
        .local_get(DESTINATION)
        .local_get(BLOCK)
        .i32_const(HEADER_BYTES)
        .i32_add();
    string_descriptor::store_address(&mut body);
    body.instructions().local_get(DESTINATION).local_get(LEN);
    string_descriptor::store_length(&mut body);
    body.instructions().local_get(DESTINATION).local_get(BLOCK);
    string_descriptor::store_allocation(&mut body);
    body.instructions().i32_const(1).end();
    body
}

/// Append a String's validated UTF-8 bytes to an owned String descriptor.
/// Returns one on success and zero if the new length cannot fit in Wasm memory
/// or its backing block cannot be reserved. The owner is unchanged on failure.
pub(super) fn append(reserve: u32, release: u32) -> Function {
    const OWNER: u32 = 0;
    const SUFFIX: u32 = 1;
    const OLD_ADDRESS: u32 = 2;
    const OLD_LENGTH: u32 = 3;
    const OLD_BLOCK: u32 = 4;
    const SUFFIX_ADDRESS: u32 = 5;
    const SUFFIX_LENGTH: u32 = 6;
    const REQUIRED: u32 = 7;
    const CAPACITY: u32 = 8;
    const BLOCK: u32 = 9;
    const NEW_CAPACITY: u32 = 10;
    const WIDE: u32 = 11;
    const MAX_BYTES: i64 = (memory::MAX_PAGES * memory::PAGE_BYTES) as i64 - HEADER_BYTES as i64;

    // Locals 0-1 are params, 2-10 are i32 scratch, 11 is an i64 scratch.
    let mut body = Function::new([(9, ValType::I32), (1, ValType::I64)]);

    body.instructions().local_get(SUFFIX);
    string_descriptor::load_length(&mut body);
    body.instructions()
        .local_tee(SUFFIX_LENGTH)
        .i32_eqz()
        .if_(BlockType::Empty)
        .i32_const(1)
        .return_()
        .end();

    body.instructions().local_get(OWNER);
    string_descriptor::load_address(&mut body);
    body.instructions().local_set(OLD_ADDRESS).local_get(OWNER);
    string_descriptor::load_length(&mut body);
    body.instructions().local_set(OLD_LENGTH).local_get(OWNER);
    string_descriptor::load_allocation(&mut body);
    body.instructions().local_set(OLD_BLOCK).local_get(SUFFIX);
    string_descriptor::load_address(&mut body);
    body.instructions()
        .local_set(SUFFIX_ADDRESS)
        .local_get(OLD_LENGTH)
        .i64_extend_i32_u()
        .local_get(SUFFIX_LENGTH)
        .i64_extend_i32_u()
        .i64_add()
        .local_tee(WIDE)
        .i64_const(MAX_BYTES)
        .i64_gt_u();
    failure_if(&mut body);

    body.instructions()
        .local_get(WIDE)
        .i32_wrap_i64()
        .local_set(REQUIRED)
        .local_get(OLD_BLOCK)
        .if_(BlockType::Empty)
        .local_get(OLD_BLOCK);
    load_capacity(&mut body);
    body.instructions()
        .local_set(CAPACITY)
        .local_get(CAPACITY)
        .local_get(REQUIRED)
        .i32_ge_u()
        .if_(BlockType::Empty)
        // An in-place append is safe even for overlapping source and target:
        // memory.copy has memmove semantics. Publish the length after copying.
        .local_get(OLD_ADDRESS)
        .local_get(OLD_LENGTH)
        .i32_add()
        .local_get(SUFFIX_ADDRESS)
        .local_get(SUFFIX_LENGTH)
        .memory_copy(0, 0)
        .local_get(OWNER)
        .local_get(REQUIRED);
    string_descriptor::store_length(&mut body);
    body.instructions().i32_const(1).return_().end().end();

    // Grow geometrically when possible, but never request more than the Wasm
    // addressable heap. If that reservation fails, retry the exact requirement.
    body.instructions()
        .local_get(REQUIRED)
        .local_set(NEW_CAPACITY)
        .local_get(OLD_BLOCK)
        .if_(BlockType::Empty)
        .local_get(CAPACITY)
        .i64_extend_i32_u()
        .i64_const(2)
        .i64_mul()
        .local_tee(WIDE)
        .i64_const(MAX_BYTES)
        .i64_le_u()
        .if_(BlockType::Empty)
        .local_get(WIDE)
        .i32_wrap_i64()
        .local_tee(NEW_CAPACITY)
        .local_get(REQUIRED)
        .i32_lt_u()
        .if_(BlockType::Empty)
        .local_get(REQUIRED)
        .local_set(NEW_CAPACITY)
        .end()
        .end()
        .end()
        .local_get(NEW_CAPACITY)
        .call(reserve)
        .local_tee(BLOCK)
        .i32_eqz()
        .if_(BlockType::Empty)
        .local_get(NEW_CAPACITY)
        .local_get(REQUIRED)
        .i32_ne()
        .if_(BlockType::Empty)
        .local_get(REQUIRED)
        .call(reserve)
        .local_set(BLOCK)
        .end()
        .end()
        .local_get(BLOCK)
        .i32_eqz();
    failure_if(&mut body);

    // Keep the old allocation live until both source ranges have been copied;
    // the suffix may itself point into that allocation.
    body.instructions()
        .local_get(BLOCK)
        .i32_const(HEADER_BYTES)
        .i32_add()
        .local_get(OLD_ADDRESS)
        .local_get(OLD_LENGTH)
        .memory_copy(0, 0)
        .local_get(BLOCK)
        .i32_const(HEADER_BYTES)
        .i32_add()
        .local_get(OLD_LENGTH)
        .i32_add()
        .local_get(SUFFIX_ADDRESS)
        .local_get(SUFFIX_LENGTH)
        .memory_copy(0, 0);

    body.instructions()
        .local_get(OWNER)
        .local_get(BLOCK)
        .i32_const(HEADER_BYTES)
        .i32_add();
    string_descriptor::store_address(&mut body);
    body.instructions().local_get(OWNER).local_get(REQUIRED);
    string_descriptor::store_length(&mut body);
    body.instructions().local_get(OWNER).local_get(BLOCK);
    string_descriptor::store_allocation(&mut body);
    body.instructions()
        .local_get(OLD_BLOCK)
        .if_(BlockType::Empty)
        .local_get(OLD_BLOCK)
        .call(release)
        .end()
        .i32_const(1)
        .end();
    body
}

fn extend_heap(body: &mut Function, fixed: bool) {
    // Calculate the aligned exclusive end in i64, including the block header.
    body.instructions()
        .global_get(CURSOR_GLOBAL)
        .local_tee(BLOCK)
        .i64_extend_i32_u()
        .i64_const(i64::from(HEADER_BYTES) + i64::from(BLOCK_ALIGN - 1))
        .i64_add()
        .local_get(LEN)
        .i64_extend_i32_u()
        .i64_add()
        .i64_const(-i64::from(BLOCK_ALIGN))
        .i64_and()
        .local_tee(END)
        .i64_const((memory::MAX_PAGES * memory::PAGE_BYTES) as i64)
        .i64_gt_u();
    failure_if(body);

    body.instructions()
        .local_get(END)
        .i64_const((memory::PAGE_BYTES - 1) as i64)
        .i64_add()
        .i64_const(16)
        .i64_shr_u()
        .i32_wrap_i64();
    if !fixed {
        body.instructions().local_tee(PAGES);
    }
    body.instructions().memory_size(0).i32_gt_u();
    if fixed {
        failure_if(body);
    } else {
        body.instructions()
            .if_(BlockType::Empty)
            .local_get(PAGES)
            .memory_size(0)
            .i32_sub()
            .memory_grow(0)
            .i32_const(-1)
            .i32_eq();
        failure_if(body);
        body.instruction(&I::End);
    }

    // Only publish the new extent after all checks, including memory.grow.
    body.instructions()
        .local_get(BLOCK)
        .local_get(END)
        .i32_wrap_i64()
        .local_get(BLOCK)
        .i32_sub()
        .i32_const(HEADER_BYTES)
        .i32_sub()
        .i32_store(header_field(CAPACITY_OFFSET))
        .local_get(END)
        .i32_wrap_i64()
        .global_set(CURSOR_GLOBAL);
}

fn unlink_block(body: &mut Function) {
    body.instructions()
        .local_get(PREVIOUS)
        .i32_eqz()
        .if_(BlockType::Empty)
        .local_get(BLOCK)
        .i32_load(header_field(NEXT_OFFSET))
        .global_set(FREE_GLOBAL)
        .else_()
        .local_get(PREVIOUS)
        .local_get(BLOCK)
        .i32_load(header_field(NEXT_OFFSET))
        .i32_store(header_field(NEXT_OFFSET))
        .end();
}

fn failure_if(body: &mut Function) {
    body.instructions()
        .if_(BlockType::Empty)
        .i32_const(0)
        .return_()
        .end();
}

// A nonterminal large free block uses its first two payload words to bound every
// block in the list suffix starting here. Removing a non-head can only
// widen the estimate relative to the remaining ranges. Never turn a
// cached bound into an address or infer adjacency from it.
const LOW: u64 = HEADER_BYTES as u64;
const HIGH: u64 = LOW + 4;

// Bound release work even for a long chain of isolated free ranges.
// Only compare blocks already linked as free. A live block's NEXT word
// can belong to the recursive cleanup worklist.
const MERGE_PROBES: i32 = 8;

fn release_large(body: &mut Function) {
    const START: u32 = 0;
    const LIMIT: u32 = 3;
    const LEFT: u32 = 4;
    const LO: u32 = 5;
    const HI: u32 = 6;
    const OTHER_END: u32 = 7;
    // Work with half-open ranges. All ends are committed and fit in u32.
    // Local 1 starts as capacity, then becomes BLOCK. PREVIOUS starts at zero.
    body.instructions()
        .local_get(START)
        .local_get(1)
        .i32_add()
        .i32_const(HEADER_BYTES)
        .i32_add()
        .local_set(LIMIT)
        .block(BlockType::Empty)
        .global_get(FREE_GLOBAL)
        .local_tee(BLOCK)
        .i32_eqz()
        .br_if(0)
        .local_get(BLOCK)
        .i32_load(header_field(NEXT_OFFSET))
        .i32_eqz()
        .if_(BlockType::Empty)
        // The only node needs no summary. Extend it directly when adjacent.
        .local_get(BLOCK)
        .local_tee(LO)
        .local_get(BLOCK)
        .i32_load(header_field(CAPACITY_OFFSET))
        .i32_add()
        .i32_const(HEADER_BYTES)
        .i32_add()
        .local_tee(HI)
        .local_get(START)
        .i32_eq()
        .if_(BlockType::Empty)
        .local_get(BLOCK)
        .local_get(LIMIT)
        .local_get(BLOCK)
        .i32_sub()
        .i32_const(HEADER_BYTES)
        .i32_sub()
        .i32_store(header_field(CAPACITY_OFFSET))
        .return_()
        .end()
        .local_get(LIMIT)
        .local_get(BLOCK)
        .i32_eq()
        .if_(BlockType::Empty)
        .local_get(START)
        .local_get(HI)
        .local_get(START)
        .i32_sub()
        .i32_const(HEADER_BYTES)
        .i32_sub()
        .i32_store(header_field(CAPACITY_OFFSET))
        .i32_const(0)
        .global_set(FREE_GLOBAL)
        .end()
        .br(1)
        .end()
        // A strict gap excludes both neighbors. Equality must still merge.
        .local_get(BLOCK)
        .i32_load(header_field(HIGH))
        .local_set(HI)
        .local_get(BLOCK)
        .i32_load(header_field(LOW))
        .local_set(LO)
        .local_get(START)
        .local_get(HI)
        .i32_gt_u()
        .br_if(0)
        .local_get(LIMIT)
        .local_get(LO)
        .i32_lt_u()
        .br_if(0)
        .i32_const(MERGE_PROBES)
        .local_set(LEFT)
        .block(BlockType::Empty)
        .loop_(BlockType::Empty)
        .local_get(BLOCK)
        .local_get(BLOCK)
        .i32_load(header_field(CAPACITY_OFFSET))
        .i32_add()
        .i32_const(HEADER_BYTES)
        .i32_add()
        .local_tee(OTHER_END)
        .local_get(START)
        .i32_eq()
        .local_get(LIMIT)
        .local_get(BLOCK)
        .i32_eq()
        .i32_or()
        .if_(BlockType::Empty);
    unlink_block(body);
    // Only an actual neighboring header can extend the range.
    body.instructions()
        .local_get(BLOCK)
        .local_get(START)
        .i32_lt_u()
        .if_(BlockType::Empty)
        .local_get(BLOCK)
        .local_set(START)
        .else_()
        .local_get(OTHER_END)
        .local_set(LIMIT)
        .end()
        .else_()
        .local_get(BLOCK)
        .local_set(PREVIOUS)
        .end()
        .local_get(BLOCK)
        .i32_load(header_field(NEXT_OFFSET))
        .local_tee(BLOCK)
        .i32_eqz()
        .br_if(1)
        .local_get(LEFT)
        .i32_const(1)
        .i32_sub()
        .local_tee(LEFT)
        .br_if(0)
        .end()
        .end()
        .local_get(START)
        .local_get(LIMIT)
        .local_get(START)
        .i32_sub()
        .i32_const(HEADER_BYTES)
        .i32_sub()
        .i32_store(header_field(CAPACITY_OFFSET))
        .end()
        // The new bounds enclose the old list and the just-released range.
        .local_get(START)
        .global_get(FREE_GLOBAL)
        .i32_store(header_field(NEXT_OFFSET))
        .global_get(FREE_GLOBAL)
        .if_(BlockType::Empty)
        .local_get(START)
        .local_get(START)
        .local_get(LO)
        .local_get(START)
        .local_get(LO)
        .i32_lt_u()
        .select()
        .i32_store(header_field(LOW))
        .local_get(START)
        .local_get(LIMIT)
        .local_get(HI)
        .local_get(LIMIT)
        .local_get(HI)
        .i32_gt_u()
        .select()
        .i32_store(header_field(HIGH))
        .end()
        .local_get(START)
        .global_set(FREE_GLOBAL);
}

/// Return a block to its size class (or the large list). Zero denotes an
/// empty or static owner.
pub(super) fn releaser(table: u32) -> Function {
    // Locals: 0 block, 1 capacity, 2 slot, 3 class, 4 shift.
    // Large release also uses locals 5..=7 for bounds and the current end.
    let mut body = Function::new([(7, ValType::I32)]);
    body.instructions()
        .local_get(0)
        .if_(BlockType::Empty)
        .local_get(0)
        .i32_load(header_field(CAPACITY_OFFSET))
        .local_tee(1)
        .i32_const(CLASS_LIMIT)
        .i32_gt_u()
        .if_(BlockType::Empty);
    release_large(&mut body);
    body.instructions().else_();
    // A small block's capacity is always an exact class size.
    emit_class(&mut body, 1, None, 3, 4);
    body.instructions()
        .local_get(0)
        .local_get(3)
        .i32_const(2)
        .i32_shl()
        .i32_const(table as i32 + HEADS_OFFSET)
        .i32_add()
        .local_tee(2)
        .i32_load(header_field(0))
        .i32_store(header_field(NEXT_OFFSET))
        .local_get(2)
        .local_get(0)
        .i32_store(header_field(0))
        .i32_const(table as i32)
        .i32_const(table as i32)
        .i64_load(bitmap_arg())
        .i64_const(1)
        .local_get(3)
        .i64_extend_i32_u()
        .i64_shl()
        .i64_or()
        .i64_store(bitmap_arg())
        .end()
        .end()
        .end();
    body
}

pub(super) fn load_capacity(body: &mut Function) {
    body.instruction(&I::I32Load(header_field(CAPACITY_OFFSET)));
}

pub(super) fn header_field(offset: u64) -> MemArg {
    MemArg {
        offset,
        ..memory_arg(Primitive::U32)
    }
}

/// Extend a large tail allocation within committed memory, or fall through to
/// the ordinary allocator. A successful extension returns directly from reserve.
pub(super) fn extend_list_tail(body: &mut Function, old: u32, required: u32, end: u32) {
    body.instructions()
        .block(BlockType::Empty)
        .local_get(old)
        .i32_eqz()
        .br_if(0)
        .local_get(old)
        .i32_load(header_field(CAPACITY_OFFSET))
        .i32_const(CLASS_LIMIT)
        .i32_le_u()
        .br_if(0)
        .local_get(old)
        .i64_extend_i32_u()
        .i64_const(i64::from(HEADER_BYTES))
        .i64_add()
        .local_get(old)
        .i32_load(header_field(CAPACITY_OFFSET))
        .i64_extend_i32_u()
        .i64_add()
        .global_get(CURSOR_GLOBAL)
        .i64_extend_i32_u()
        .i64_ne()
        .br_if(0)
        .local_get(old)
        .i64_extend_i32_u()
        .i64_const(i64::from(HEADER_BYTES))
        .i64_add()
        .local_get(required)
        .i64_extend_i32_u()
        .i64_add()
        .i64_const(i64::from(BLOCK_ALIGN - 1))
        .i64_add()
        .i64_const(-i64::from(BLOCK_ALIGN))
        .i64_and()
        .local_tee(end)
        .i64_const((memory::MAX_PAGES * memory::PAGE_BYTES) as i64)
        .i64_gt_u()
        .br_if(0)
        .local_get(end)
        .memory_size(0)
        .i64_extend_i32_u()
        .i64_const(16)
        .i64_shl()
        .i64_gt_u()
        .br_if(0)
        .local_get(old)
        .local_get(end)
        .i32_wrap_i64()
        .local_get(old)
        .i32_sub()
        .i32_const(HEADER_BYTES)
        .i32_sub()
        .i32_store(header_field(CAPACITY_OFFSET))
        .local_get(end)
        .i32_wrap_i64()
        .global_set(CURSOR_GLOBAL)
        .i32_const(1)
        .return_()
        .end();
}

#[test]
fn emitted_size_classes_match_every_request_and_its_release() {
    use wasm_encoder::{
        CodeSection, ExportKind, ExportSection, FunctionSection, Module, TypeSection,
    };
    let mut module = Module::new();
    let mut types = TypeSection::new();
    types.ty().function([ValType::I32], [ValType::I32; 3]);
    module.section(&types);
    module.section(FunctionSection::new().function(0));
    module.section(ExportSection::new().export("class", ExportKind::Func, 0));
    let mut body = Function::new([(4, ValType::I32)]);
    emit_class(&mut body, 0, Some(1), 2, 3);
    emit_class(&mut body, 1, None, 4, 3);
    body.instructions()
        .local_get(1)
        .local_get(2)
        .local_get(4)
        .end();
    module.section(CodeSection::new().function(&body));
    let engine = wasmi::Engine::default();
    let wasm = wasmi::Module::new(&engine, &module.finish()[..]).unwrap();
    let mut store = wasmi::Store::new(&engine, ());
    let instance = wasmi::Linker::new(&engine)
        .instantiate_and_start(&mut store, &wasm)
        .unwrap();
    let class = instance
        .get_typed_func::<u32, (u32, u32, u32)>(&store, "class")
        .unwrap();
    let mut index = 0;
    let mut last = 4;
    for n in 0..=CLASS_LIMIT as u32 {
        let capacity = super::allocator_block_size(u64::from(n)).unwrap();
        if last != capacity {
            index += 1;
            last = capacity;
        }
        assert_eq!(
            class.call(&mut store, n).unwrap(),
            (capacity, index, index),
            "request {n}"
        );
    }
    assert_eq!(index + 1, CLASS_COUNT);
}

#[cfg(test)]
fn test_heap(pages: u64, fixed: bool) -> (wasmi::Store<()>, wasmi::Instance) {
    use wasm_encoder::{
        CodeSection, ConstExpr, ExportKind, ExportSection, FunctionSection, GlobalSection,
        GlobalType, MemorySection, MemoryType, Module, TypeSection,
    };
    let mut module = Module::new();
    let mut types = TypeSection::new();
    types.ty().function([ValType::I32], [ValType::I32]);
    types.ty().function([ValType::I32], []);
    module.section(&types);
    module.section(FunctionSection::new().function(0).function(1));
    module.section(MemorySection::new().memory(MemoryType {
        minimum: pages,
        maximum: Some(if fixed { pages } else { pages + 8 }),
        memory64: false,
        shared: false,
        page_size_log2: None,
    }));
    let mut globals = GlobalSection::new();
    for index in 0..=FREE_GLOBAL {
        let value = if index == CURSOR_GLOBAL { 1024 } else { 0 };
        globals.global(
            GlobalType {
                val_type: ValType::I32,
                mutable: true,
                shared: false,
            },
            &ConstExpr::i32_const(value),
        );
    }
    module.section(&globals);
    module.section(
        ExportSection::new()
            .export("memory", ExportKind::Memory, 0)
            .export("large", ExportKind::Global, FREE_GLOBAL)
            .export("cursor", ExportKind::Global, CURSOR_GLOBAL)
            .export("alloc", ExportKind::Func, 0)
            .export("free", ExportKind::Func, 1),
    );
    module.section(
        CodeSection::new()
            .function(&reserve(0, fixed))
            .function(&releaser(0)),
    );
    let engine = wasmi::Engine::default();
    let wasm = wasmi::Module::new(&engine, &module.finish()[..]).unwrap();
    let mut store = wasmi::Store::new(&engine, ());
    let instance = wasmi::Linker::new(&engine)
        .instantiate_and_start(&mut store, &wasm)
        .unwrap();
    (store, instance)
}

#[test]
fn fragmented_reservations_reuse_committed_pages() {
    for fixed in [true, false] {
        for (initial, requests) in [
            (vec![80000, 80000], vec![160008]),
            (vec![160008], vec![79999, 80000]),
            (vec![160008], vec![9, 159988]),
        ] {
            let (mut store, instance) = test_heap(3, fixed);
            let alloc = instance
                .get_typed_func::<u32, u32>(&store, "alloc")
                .unwrap();
            let free = instance.get_typed_func::<u32, ()>(&store, "free").unwrap();
            let memory = instance.get_memory(&store, "memory").unwrap();
            let blocks: Vec<_> = initial
                .iter()
                .map(|&size| alloc.call(&mut store, size).unwrap())
                .collect();
            for block in blocks {
                assert_ne!(block, 0);
                free.call(&mut store, block).unwrap();
            }
            let mut end = 1024;
            let mut free_after = vec![];
            for &size in &requests {
                let ptr = alloc.call(&mut store, size).unwrap();
                assert_eq!(ptr, end, "fixed={fixed} {initial:?} -> {requests:?}");
                free_after.push(ptr);
                end += 8 + size.next_multiple_of(4);
            }
            for ptr in free_after {
                free.call(&mut store, ptr).unwrap();
            }
            assert_eq!(memory.size(&store), 3);
        }
    }
}

#[test]
fn split_threshold_preserves_exact_classes_and_alignment() {
    for tail in [65536, 65540] {
        let (mut store, instance) = test_heap(3, true);
        let alloc = instance
            .get_typed_func::<u32, u32>(&store, "alloc")
            .unwrap();
        let free = instance.get_typed_func::<u32, ()>(&store, "free").unwrap();
        let memory = instance.get_memory(&store, "memory").unwrap();
        let original = 65540 + 8 + tail;
        let block = alloc.call(&mut store, original).unwrap();
        free.call(&mut store, block).unwrap();
        assert_eq!(alloc.call(&mut store, 65537).unwrap(), block);
        let cap = u32::from_le_bytes(memory.data(&store)[1024..1028].try_into().unwrap());
        assert_eq!(cap, if tail == 65536 { original } else { 65540 });
        let next = alloc.call(&mut store, 65537).unwrap();
        if tail == 65536 {
            assert_eq!(next, 0);
        } else {
            assert_eq!(next, block + 65540 + 8);
            free.call(&mut store, next).unwrap();
        }
        free.call(&mut store, block).unwrap();
        assert_eq!(alloc.call(&mut store, original).unwrap(), block);
        free.call(&mut store, block).unwrap();
    }
}

#[test]
fn joining_both_neighbors_skips_unrelated_heads_and_live_guards() {
    let (mut store, instance) = test_heap(6, true);
    let alloc = instance
        .get_typed_func::<u32, u32>(&store, "alloc")
        .unwrap();
    let free = instance.get_typed_func::<u32, ()>(&store, "free").unwrap();
    let memory = instance.get_memory(&store, "memory").unwrap();
    let [a, b, c, guard, other] =
        [80000, 80000, 80000, 8, 70000].map(|n| alloc.call(&mut store, n).unwrap());
    assert_ne!(other, 0);
    memory
        .write(&mut store, guard as usize + 8, b"sentinel")
        .unwrap();
    for p in [c, a, other, b] {
        free.call(&mut store, p).unwrap();
    }
    let total = 240016;
    for i in 0..1024 {
        assert_eq!(alloc.call(&mut store, total + 1).unwrap(), 0);
        assert_eq!(alloc.call(&mut store, total).unwrap(), a);
        free.call(&mut store, a).unwrap();
        for p in [a, b, c] {
            assert_eq!(alloc.call(&mut store, 80000).unwrap(), p);
        }
        for p in if i % 2 == 0 { [c, a, b] } else { [a, c, b] } {
            free.call(&mut store, p).unwrap();
        }
    }
    assert_eq!(alloc.call(&mut store, total).unwrap(), a);
    assert_eq!(alloc.call(&mut store, 70000).unwrap(), other);
    assert_eq!(
        &memory.data(&store)[guard as usize + 8..guard as usize + 16],
        b"sentinel"
    );
    for p in [a, guard, other] {
        free.call(&mut store, p).unwrap();
    }
}

#[test]
fn splitting_a_large_head_copies_bounds_before_the_overlapping_header_write() {
    let (mut store, instance) = test_heap(6, true);
    let alloc = instance
        .get_typed_func::<u32, u32>(&store, "alloc")
        .unwrap();
    let free = instance.get_typed_func::<u32, ()>(&store, "free").unwrap();
    let [first, guard, second, last] =
        [160008, 4, 80000, 80000].map(|n| alloc.call(&mut store, n).unwrap());
    assert_ne!(last, 0);
    for p in [second, first] {
        free.call(&mut store, p).unwrap();
    }
    // A 4-byte payload puts the split header exactly at first + HIGH.
    assert_eq!(alloc.call(&mut store, 4).unwrap(), first);
    free.call(&mut store, last).unwrap();
    // Only the second block and its right neighbor can satisfy this.
    assert_eq!(alloc.call(&mut store, 160008).unwrap(), second);
    for p in [first, guard, second] {
        free.call(&mut store, p).unwrap();
    }
}

#[test]
fn removing_a_non_head_cannot_make_live_bytes_look_like_a_neighbor() {
    let (mut store, instance) = test_heap(7, true);
    let alloc = instance
        .get_typed_func::<u32, u32>(&store, "alloc")
        .unwrap();
    let free = instance.get_typed_func::<u32, ()>(&store, "free").unwrap();
    let memory = instance.get_memory(&store, "memory").unwrap();
    let [a, g, b, h, c, d] =
        [70000, 4, 70000, 4, 90000, 80000].map(|n| alloc.call(&mut store, n).unwrap());
    assert_ne!(d, 0);
    for p in [c, b, a] {
        free.call(&mut store, p).unwrap();
    }
    // Remove c while a's conservative upper bound still ends at d.
    assert_eq!(alloc.call(&mut store, 90000).unwrap(), c);
    memory
        .write(&mut store, c as usize + 8, b"sentinel")
        .unwrap();
    free.call(&mut store, d).unwrap();
    assert_eq!(alloc.call(&mut store, 170008).unwrap(), 0);
    assert_eq!(
        &memory.data(&store)[c as usize + 8..c as usize + 16],
        b"sentinel"
    );
    free.call(&mut store, c).unwrap();
    assert_eq!(alloc.call(&mut store, 170008).unwrap(), c);
    for p in [g, h, c] {
        free.call(&mut store, p).unwrap();
    }
}

#[test]
fn mixed_churn_partitions_the_heap_without_lost_or_overlapping_blocks() {
    use std::collections::BTreeMap;
    for fixed in [false, true] {
        let (mut store, instance) = test_heap(18, fixed);
        let alloc = instance
            .get_typed_func::<u32, u32>(&store, "alloc")
            .unwrap();
        let free = instance.get_typed_func::<u32, ()>(&store, "free").unwrap();
        let memory = instance.get_memory(&store, "memory").unwrap();
        let global = |store: &wasmi::Store<()>, name: &str| {
            instance
                .get_global(store, name)
                .unwrap()
                .get(store)
                .i32()
                .unwrap() as u32
        };
        let mut live = BTreeMap::<u32, (u32, u8)>::new();
        let mut seed = 173u32;
        for step in 0..6000 {
            seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
            if !live.is_empty() && (seed % 10 < 4 || live.len() >= 32) {
                let p = *live.keys().nth((seed >> 8) as usize % live.len()).unwrap();
                live.remove(&p);
                free.call(&mut store, p).unwrap();
            } else {
                let sizes = [
                    0,
                    1,
                    9,
                    33,
                    1024,
                    65535,
                    65536,
                    65537,
                    69999,
                    80000,
                    140009,
                    330000,
                    u32::MAX,
                ];
                let n = sizes[(seed >> 8) as usize % sizes.len()];
                let ptr = alloc.call(&mut store, n).unwrap();
                if ptr != 0 {
                    assert!(live.insert(ptr, (n, step as u8)).is_none());
                    memory
                        .write(&mut store, ptr as usize + 8, &[step as u8])
                        .unwrap();
                }
            }
            let bytes = memory.data(&store);
            let word =
                |p: u32| u32::from_le_bytes(bytes[p as usize..p as usize + 4].try_into().unwrap());
            let mut blocks = BTreeMap::new();
            for (&p, &(n, tag)) in &live {
                assert!(word(p) >= n);
                assert_eq!(bytes[p as usize + 8], tag);
                blocks.insert(p, word(p));
            }
            for class in 0..=CLASS_COUNT {
                let mut p = if class == CLASS_COUNT {
                    global(&store, "large")
                } else {
                    let head = word(HEADS_OFFSET as u32 + class * 4);
                    assert_eq!(head != 0, word((class / 32) * 4) & (1 << (class % 32)) != 0);
                    head
                };
                let mut lower = 0;
                let mut upper = u32::MAX;
                while p != 0 {
                    let cap = word(p);
                    if class == CLASS_COUNT {
                        // Every range must fit every preceding summary, including
                        // after removal from the middle or a split at the head.
                        if word(p + 4) != 0 {
                            lower = lower.max(word(p + LOW as u32));
                            upper = upper.min(word(p + HIGH as u32));
                        }
                        assert!(p >= lower && p + 8 + cap <= upper);
                    }
                    assert_eq!(cap > CLASS_LIMIT as u32, class == CLASS_COUNT);
                    assert!(blocks.insert(p, cap).is_none());
                    p = word(p + 4);
                }
            }
            let mut cursor = 1024;
            for (p, cap) in blocks {
                assert_eq!(p, cursor);
                assert!(cap > 0 && cap % 4 == 0);
                cursor += 8 + cap;
            }
            assert_eq!(cursor, global(&store, "cursor"));
            assert!(cursor as usize <= bytes.len());
        }
        for p in live.into_keys() {
            free.call(&mut store, p).unwrap();
        }
    }
}

#[test]
fn repeated_non_head_reuse_preserves_both_large_blocks_after_exhaustion() {
    let (mut store, instance) = test_heap(3, true);
    let alloc = instance
        .get_typed_func::<u32, u32>(&store, "alloc")
        .unwrap();
    let free = instance.get_typed_func::<u32, ()>(&store, "free").unwrap();
    let big = alloc.call(&mut store, 70000).unwrap();
    // Keep a live separator so these free blocks cannot merge.
    let guard = alloc.call(&mut store, 4).unwrap();
    let small = alloc.call(&mut store, 65537).unwrap();
    assert!(big > 0 && guard > big && small > guard);
    for _ in 0..4096 {
        free.call(&mut store, big).unwrap();
        free.call(&mut store, small).unwrap();
        // Neither free block fits. Do not unlink either on refusal.
        assert_eq!(alloc.call(&mut store, 70001).unwrap(), 0);
        assert_eq!(alloc.call(&mut store, 69999).unwrap(), big);
        assert_eq!(alloc.call(&mut store, 65537).unwrap(), small);
        assert_eq!(alloc.call(&mut store, 65537).unwrap(), 0);
    }
    free.call(&mut store, small).unwrap();
    free.call(&mut store, big).unwrap();
    free.call(&mut store, guard).unwrap();
}

#[test]
fn mixed_free_classes_preserve_smaller_heads_and_refusal_is_atomic() {
    let (mut store, instance) = test_heap(3, true);
    let alloc = instance
        .get_typed_func::<u32, u32>(&store, "alloc")
        .unwrap();
    let free = instance.get_typed_func::<u32, ()>(&store, "free").unwrap();
    let [a, b, c, d, e] = [4, 12, 12, 65536, 70000].map(|n| alloc.call(&mut store, n).unwrap());
    assert!(a > 0 && a < b && b < c && c < d && d < e);
    for ptr in [a, b, c, d, e] {
        free.call(&mut store, ptr).unwrap();
    }
    assert_eq!(alloc.call(&mut store, u32::MAX).unwrap(), 0);
    for (request, expected) in [(9, c), (65536, d), (12, b), (1, a), (70000, e)] {
        assert_eq!(alloc.call(&mut store, request).unwrap(), expected);
    }
    assert_eq!(alloc.call(&mut store, 65536).unwrap(), 0);
    for _ in 0..256 {
        for block in [b, c, a] {
            free.call(&mut store, block).unwrap();
        }
        for (size, block) in [(0, a), (12, c), (12, b)] {
            assert_eq!(alloc.call(&mut store, size).unwrap(), block);
        }
    }
}
