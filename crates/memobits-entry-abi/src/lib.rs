//! Private wire format shared by the Wasm backend and runner.
// Emission, lowering and ABI helpers carry their context explicitly (layout, frame,
// function, locals, ...). Bundling those into one-use parameter structs would
// add indirection without clarifying the code, so the lint is allowed here.
#![allow(clippy::too_many_arguments)]

pub const SECTION: &str = "memobits.entry";
/// Versioned per-export outcome metadata for library artifacts.
pub const LIBRARY_SECTION: &str = "memobits.library.exports";
pub const ENTRY_EXPORT: &str = "main";
pub const MEMORY_EXPORT: &str = "__mb_entry_memory_v1";
pub const RESULT_ALIGNMENT: u32 = 16;
pub const ERROR_ID_BYTES: u32 = 4;
pub const MAX_NESTED_OPTION_DEPTH: u32 = 32;
pub(crate) const VERSION: u8 = 12;
pub(crate) const HEADER_BYTES: usize = 13;
pub(crate) const MAX_NAME_BYTES: usize = 4096;
pub(crate) const LIBRARY_VERSION: u8 = 1;

pub mod aggregate;
mod error_fields;
mod metadata;
mod scalar;
#[cfg(test)]
mod tests;

pub use error_fields::{parse_error_fields, ErrorField, VariantLayout};
pub use metadata::{LibraryMetadata, Metadata};
pub use scalar::{Family, Scalar};
