use serde::{Deserialize, Serialize};

pub const SECTION: &str = "memobits.package.interface";
pub const BUNDLED_DEPENDENCY_SECTION: &str = "memobits.package.dependency";
pub const PACKAGE_MEMORY_EXPORT: &str = "__memobits_package_memory_v1";
pub const PACKAGE_RELEASE_EXPORT: &str = "__memobits_package_release_v1";
pub const PACKAGE_RESERVE_EXPORT: &str = "__memobits_package_reserve_v1";
pub const FORMAT_VERSION: u16 = 12;
pub(crate) const BUNDLE_FORMAT_VERSION: u16 = 1;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BundledDependency {
    pub module: String,
    pub exports: Vec<String>,
    pub wasm: Vec<u8>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PackageInterface {
    pub format_version: u16,
    pub package: PackageIdentity,
    /// Entries must be sorted by alias when encoded.
    pub exports: Vec<PackageExport>,
    /// Canonical record layouts referenced by exported function signatures.
    #[serde(default)]
    pub types: Vec<PackageType>,
    /// Canonical enum layouts referenced by exported function signatures.
    #[serde(default)]
    pub enums: Vec<PackageEnum>,
    /// Public type aliases selected by dependency manifests.
    #[serde(default)]
    pub type_exports: Vec<PackageTypeExport>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PackageIdentity {
    pub name: String,
    pub version: Option<String>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PackageExport {
    /// Public manifest alias used by importing packages.
    pub alias: String,
    /// Source definition target, for example `math::add`.
    pub target: String,
    pub signature: FunctionSignature,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PackageTypeExport {
    pub alias: String,
    pub target: String,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PackageType {
    /// Module path that owns this nominal type, for example `geometry`.
    pub module: String,
    pub name: String,
    pub size: u32,
    pub align: u32,
    pub fields: Vec<RecordField>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PackageEnum {
    pub module: String,
    pub name: String,
    pub size: u32,
    pub align: u32,
    pub tag_size: u32,
    pub variants: Vec<PackageEnumVariant>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PackageEnumVariant {
    pub name: String,
    pub fields: Vec<EnumField>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct EnumField {
    pub offset: u32,
    pub ty: ValueType,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RecordField {
    pub name: String,
    pub public: bool,
    pub offset: u32,
    pub ty: ValueType,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FunctionSignature {
    pub parameters: Vec<Parameter>,
    /// `None` represents a unit result.
    pub result: Option<ValueType>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Parameter {
    pub access: ParameterAccess,
    pub ty: ValueType,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ParameterAccess {
    Owned,
    Borrow,
    Share,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ValueType {
    /// Empty tuple parameter, represented by the core Wasm zero-sized-value
    /// sentinel pointer. Package calls must not read or retain this pointer.
    Unit,
    /// Owned String descriptor in the package module's private memory. The
    /// runtime bridge copies bytes at each module boundary.
    String,
    /// Owned homogeneous List, recursively described so the runtime can copy
    /// every nested descriptor and clean each module's allocations.
    List(Box<ValueType>),
    /// Fixed-size inline array stored in canonical element order.
    Array {
        element: Box<ValueType>,
        length: u32,
    },
    /// Nominal record reference. Its canonical layout is stored once in the
    /// package interface's `types` table.
    Record {
        module: String,
        name: String,
    },
    Enum {
        module: String,
        name: String,
    },
    /// The source-level `(borrow string)? from parameter` result. The
    /// parameter index is part of the ABI because the returned view must be
    /// rehomed into the caller's original String storage.
    BorrowedStringOption {
        source_parameter: u32,
    },
    /// A nested `Option` chain whose Some leaf contains the borrowed String
    /// descriptor. `depth` is at least two; depth one uses the legacy variant.
    BorrowedStringOptionChain {
        source_parameter: u32,
        depth: u32,
    },
    /// Borrowed String Option field inside a record. The function result
    /// wrapper records the source parameter and path to this field.
    BorrowedStringOptionField {
        depth: u32,
    },
    /// Record result with one borrowed String Option leaf at `field_path`.
    BorrowedStringOptionRecord {
        source_parameter: u32,
        depth: u32,
        module: String,
        name: String,
        field_path: Vec<u32>,
    },
    /// Fixed array result whose elements are borrowed String Option chains.
    /// Each element gets a caller-owned descriptor slot when rehomed.
    BorrowedStringOptionArray {
        source_parameter: u32,
        depth: u32,
        length: u32,
    },
    /// Enum result with one borrowed Option chain in a declared variant payload.
    BorrowedStringOptionEnum {
        source_parameter: u32,
        depth: u32,
        module: String,
        name: String,
        variant_index: u32,
        field_index: u32,
    },
    Bool,
    Char,
    I8,
    I16,
    I32,
    I64,
    U8,
    U16,
    U32,
    U64,
    F32,
    F64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Error {
    Invalid(String),
    MissingSection,
    DuplicateSection,
}

impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Invalid(message) => f.write_str(message),
            Self::MissingSection => write!(f, "missing {SECTION} custom section"),
            Self::DuplicateSection => write!(f, "duplicate {SECTION} custom sections"),
        }
    }
}

impl std::error::Error for Error {}

impl FunctionSignature {
    /// A direct Core call may never pass an address between guest memories.
    pub fn requires_memory_bridge(&self) -> bool {
        self.result
            .as_ref()
            .is_some_and(ValueType::is_owned_aggregate)
            || self
                .parameters
                .iter()
                .any(|p| p.ty.is_owned_aggregate() || p.access != ParameterAccess::Owned)
    }
}
