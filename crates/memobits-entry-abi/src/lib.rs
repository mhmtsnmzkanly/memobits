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
/// Version 2 replaced the three-state Attempt family with a `T ?! E` family and
/// added the optional payload offset. Version 3 adds one bounded nested-option
/// entry family while continuing to decode version 2 metadata. Version 4 adds
/// Unit result successes while preserving prior versions. Version 5 carries
/// a bounded primitive/String-field description for returned Error values. Version 6
/// extends scalar nested options to sixteen levels; the same offset encoding
/// now permits thirty-two. Version 7 allows dotted
/// field paths for nested Error records. Version 8 describes primitive Lists,
/// version 9 adds `List<String>`, version 10 adds recursive Lists in Error
/// fields, version 11 adds unit-enum Error fields, and version 12 adds primitive
/// payload-enum Error fields.
pub const MAX_NESTED_OPTION_DEPTH: u32 = 32;
pub(crate) const VERSION: u8 = 12;
pub(crate) const HEADER_BYTES: usize = 13;
pub(crate) const MAX_NAME_BYTES: usize = 4096;
pub(crate) const LIBRARY_VERSION: u8 = 1;

mod error_fields;
mod metadata;
mod scalar;
#[cfg(test)]
mod tests;

pub use error_fields::{parse_error_fields, ErrorField, VariantLayout};
pub use metadata::{LibraryMetadata, Metadata};
pub use scalar::{Family, Scalar};
