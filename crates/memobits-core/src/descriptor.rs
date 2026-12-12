//! Compiler-internal Wasm32 layout shared by String and List descriptors.

use wasm_encoder::{Function, Instruction, MemArg};

pub(crate) const ADDRESS_OFFSET: u32 = 0;
pub(crate) const LENGTH_OFFSET: u32 = 4;
// Zero is static storage. Otherwise this is the owned block's header address.
pub(crate) const ALLOCATION_OFFSET: u32 = 8;
pub const SIZE: u32 = 12;
pub const ALIGN: u32 = 4;

pub fn load_address(body: &mut Function) {
    load_field(body, ADDRESS_OFFSET);
}

pub fn load_length(body: &mut Function) {
    load_field(body, LENGTH_OFFSET);
}

pub fn load_allocation(body: &mut Function) {
    load_field(body, ALLOCATION_OFFSET);
}

pub(crate) fn field(offset: u32) -> MemArg {
    MemArg {
        offset: u64::from(offset),
        align: ALIGN.trailing_zeros(),
        target: wasm_encoder::MemArgTarget::Memory(0),
        ordering: None,
    }
}

fn load_field(body: &mut Function, offset: u32) {
    body.instruction(&Instruction::I32Load(field(offset)));
}

pub fn store_address(body: &mut Function) {
    store_field(body, ADDRESS_OFFSET);
}

pub fn store_length(body: &mut Function) {
    store_field(body, LENGTH_OFFSET);
}

pub fn store_allocation(body: &mut Function) {
    store_field(body, ALLOCATION_OFFSET);
}

fn store_field(body: &mut Function, offset: u32) {
    body.instruction(&Instruction::I32Store(field(offset)));
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn descriptor_fields_share_the_wasm32_word_layout_and_access_encoding() {
        assert_eq!(
            (ADDRESS_OFFSET, LENGTH_OFFSET, ALLOCATION_OFFSET),
            (0, 4, 8)
        );
        assert_eq!((SIZE, ALIGN), (12, 4));

        let mut body = Function::new([]);
        for load in [load_address, load_length, load_allocation] {
            body.instructions().local_get(0);
            load(&mut body);
            body.instructions().drop();
        }
        for store in [store_address, store_length, store_allocation] {
            body.instructions().local_get(0).i32_const(0);
            store(&mut body);
        }
        body.instructions().end();

        assert_eq!(
            body.into_raw_body(),
            [
                0, // no locals
                0x20, 0, 0x28, 2, 0, 0x1a, // load and discard address
                0x20, 0, 0x28, 2, 4, 0x1a, // load and discard length
                0x20, 0, 0x28, 2, 8, 0x1a, // load and discard allocation handle
                0x20, 0, 0x41, 0, 0x36, 2, 0, // store address
                0x20, 0, 0x41, 0, 0x36, 2, 4, // store length
                0x20, 0, 0x41, 0, 0x36, 2, 8, // store allocation handle
                0x0b,
            ]
        );
    }
}
