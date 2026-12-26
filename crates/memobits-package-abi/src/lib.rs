//! Versioned interface metadata for locally-built Memobits Wasm packages.
// Emission, lowering and ABI helpers carry their context explicitly (layout, frame,
// function, locals, ...). Bundling those into one-use parameter structs would
// add indirection without clarifying the code, so the lint is allowed here.
#![allow(clippy::too_many_arguments)]

pub mod artifact;
mod codec;
mod layout;
mod model;
mod transport;

pub use codec::{append_bundled_dependency, bundled_dependencies, linked_interface};
pub use layout::value_storage_size;
pub use model::{
    BundledDependency, EnumField, Error, FunctionSignature, PackageEnum, PackageEnumVariant,
    PackageExport, PackageIdentity, PackageInterface, PackageType, PackageTypeExport, Parameter,
    ParameterAccess, RecordField, ValueType, BUNDLED_DEPENDENCY_SECTION, FORMAT_VERSION,
    PACKAGE_MEMORY_EXPORT, PACKAGE_RELEASE_EXPORT, PACKAGE_RESERVE_EXPORT, SECTION,
};
pub use transport::{
    copy_owned_value, copy_owned_value_with_aggregates, copy_owned_value_with_types,
    copy_package_bytes, copy_value_with_aggregates, rehome_borrowed_string_enum_option_chain,
    rehome_borrowed_string_option, rehome_borrowed_string_option_array,
    rehome_borrowed_string_option_chain, rehome_borrowed_string_record_option_chain,
    release_owned_value, release_owned_value_with_aggregates, release_owned_value_with_types,
    validate_package_utf8, validate_reserved_block, validate_reserved_capacity, DirectMemory,
    GuestMemory,
};

#[cfg(test)]
mod tests;
