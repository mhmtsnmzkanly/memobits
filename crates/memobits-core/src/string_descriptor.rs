//! Strings count UTF-8 bytes. A literal carries no allocation handle.
pub use super::descriptor::{
    load_address, load_allocation, load_length, store_address, store_allocation, store_length,
    ALIGN, SIZE,
};
use super::descriptor::{ADDRESS_OFFSET, LENGTH_OFFSET};

pub fn encode(address: u32, byte_length: u32) -> [u8; SIZE as usize] {
    let mut bytes = [0; SIZE as usize];
    for (offset, value) in [(ADDRESS_OFFSET, address), (LENGTH_OFFSET, byte_length)] {
        let start = offset as usize;
        bytes[start..start + size_of::<u32>()].copy_from_slice(&value.to_le_bytes());
    }
    bytes
}
