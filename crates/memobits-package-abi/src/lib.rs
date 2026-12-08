//! Versioned interface metadata for locally-built Memobits Wasm packages.
// Emission, lowering and ABI helpers carry their context explicitly (layout, frame,
// function, locals, ...). Bundling those into one-use parameter structs would
// add indirection without clarifying the code, so the lint is allowed here.
#![allow(clippy::too_many_arguments)]

use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;

pub const SECTION: &str = "memobits.package.interface";
pub const BUNDLED_DEPENDENCY_SECTION: &str = "memobits.package.dependency";
pub const PACKAGE_MEMORY_EXPORT: &str = "__memobits_package_memory_v1";
pub const PACKAGE_RELEASE_EXPORT: &str = "__memobits_package_release_v1";
pub const PACKAGE_RESERVE_EXPORT: &str = "__memobits_package_reserve_v1";
pub const FORMAT_VERSION: u16 = 12;
const OLDEST_FORMAT_VERSION: u16 = 1;
const BUNDLE_FORMAT_VERSION: u16 = 1;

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

fn align_up(value: u32, align: u32) -> Option<u32> {
    value
        .checked_add(align - 1)
        .map(|value| value & !(align - 1))
}

fn split_record_path(path: &str) -> (&str, &str) {
    path.rsplit_once("::").unwrap_or(("", path))
}

fn value_references_exist(ty: &ValueType, type_ids: &BTreeSet<(&str, &str)>) -> bool {
    match ty {
        ValueType::Record { module, name }
        | ValueType::Enum { module, name }
        | ValueType::BorrowedStringOptionRecord { module, name, .. }
        | ValueType::BorrowedStringOptionEnum { module, name, .. } => {
            type_ids.contains(&(module, name))
        }
        ValueType::List(element) => {
            !matches!(element.as_ref(), ValueType::Unit)
                && value_references_exist(element, type_ids)
        }
        ValueType::Array { element, length } => {
            *length > 0 && value_references_exist(element, type_ids)
        }
        _ => true,
    }
}

fn module_path(value: &str) -> bool {
    value.is_empty() || definition_path(value)
}

fn contains_borrowed_option_field(
    ty: &ValueType,
    types: &[PackageType],
    enums: &[PackageEnum],
    active: &mut BTreeSet<(String, String)>,
) -> bool {
    match ty {
        ValueType::BorrowedStringOptionField { .. }
        | ValueType::BorrowedStringOptionRecord { .. }
        | ValueType::BorrowedStringOptionEnum { .. } => true,
        ValueType::List(element) | ValueType::Array { element, .. } => {
            contains_borrowed_option_field(element, types, enums, active)
        }
        ValueType::Record { module, name } => {
            let key = (module.clone(), name.clone());
            if !active.insert(key.clone()) {
                return false;
            }
            let found = types
                .iter()
                .find(|record| record.module == *module && record.name == *name)
                .is_some_and(|record| {
                    record.fields.iter().any(|field| {
                        contains_borrowed_option_field(&field.ty, types, enums, active)
                    })
                });
            active.remove(&key);
            found
        }
        ValueType::Enum { module, name } => {
            let key = (module.clone(), name.clone());
            if !active.insert(key.clone()) {
                return false;
            }
            let found = enums
                .iter()
                .find(|enumeration| enumeration.module == *module && enumeration.name == *name)
                .is_some_and(|enumeration| {
                    enumeration
                        .variants
                        .iter()
                        .flat_map(|variant| &variant.fields)
                        .any(|field| {
                            contains_borrowed_option_field(&field.ty, types, enums, active)
                        })
                });
            active.remove(&key);
            found
        }
        _ => false,
    }
}

fn storage_layout_for(
    ty: &ValueType,
    interface: &PackageInterface,
    active: &mut Vec<(String, String)>,
) -> Result<(u32, u32), Error> {
    let layout = match ty {
        ValueType::Bool | ValueType::I8 | ValueType::U8 => (1, 1),
        ValueType::I16 | ValueType::U16 => (2, 2),
        ValueType::Char | ValueType::I32 | ValueType::U32 | ValueType::F32 => (4, 4),
        ValueType::I64 | ValueType::U64 | ValueType::F64 => (8, 8),
        ValueType::String | ValueType::List(_) => (12, 4),
        ValueType::BorrowedStringOption { .. } => (8, 4),
        ValueType::BorrowedStringOptionChain { depth, .. } => (
            depth
                .checked_add(1)
                .and_then(|slots| slots.checked_mul(4))
                .ok_or_else(|| Error::Invalid("borrowed option size overflow".into()))?,
            4,
        ),
        ValueType::BorrowedStringOptionField { depth } => (
            depth
                .checked_add(1)
                .and_then(|slots| slots.checked_mul(4))
                .ok_or_else(|| Error::Invalid("borrowed option field size overflow".into()))?,
            4,
        ),
        ValueType::BorrowedStringOptionEnum { module, name, .. } => {
            let enumeration = interface
                .enums
                .iter()
                .find(|enumeration| enumeration.module == *module && enumeration.name == *name)
                .ok_or_else(|| {
                    Error::Invalid(format!("unresolved package enum '{module}::{name}'"))
                })?;
            (enumeration.size, enumeration.align)
        }
        ValueType::BorrowedStringOptionArray { depth, length, .. } => {
            let element_size = depth
                .checked_add(1)
                .and_then(|slots| slots.checked_mul(4))
                .ok_or_else(|| {
                    Error::Invalid("borrowed option array element size overflow".into())
                })?;
            let stride = align_up(element_size, 4)
                .ok_or_else(|| Error::Invalid("borrowed option array stride overflow".into()))?;
            (
                stride.checked_mul(*length).ok_or_else(|| {
                    Error::Invalid("borrowed option array layout exceeds 32-bit size".into())
                })?,
                4,
            )
        }
        ValueType::Array { element, length } => {
            if *length == 0 {
                return Err(Error::Invalid("package arrays cannot be empty".into()));
            }
            let (element_size, element_align) = storage_layout_for(element, interface, active)?;
            let stride = align_up(element_size, element_align)
                .ok_or_else(|| Error::Invalid("package array layout exceeds 32-bit size".into()))?;
            (
                stride.checked_mul(*length).ok_or_else(|| {
                    Error::Invalid("package array layout exceeds 32-bit size".into())
                })?,
                element_align,
            )
        }
        ValueType::Record { module, name }
        | ValueType::BorrowedStringOptionRecord { module, name, .. } => {
            let key = (module.clone(), name.clone());
            if active.contains(&key) {
                return Err(Error::Invalid(format!(
                    "package record '{}::{}' contains itself by value",
                    module, name
                )));
            }
            let record = interface
                .types
                .iter()
                .find(|record| record.module == *module && record.name == *name)
                .ok_or_else(|| {
                    Error::Invalid(format!("unresolved package record '{module}::{name}'"))
                })?;
            active.push(key);
            let mut offset = 0u32;
            let mut align = 1u32;
            for field in &record.fields {
                let (size, field_align) = storage_layout_for(&field.ty, interface, active)?;
                offset = align_up(offset, field_align)
                    .and_then(|offset| offset.checked_add(size))
                    .ok_or_else(|| {
                        Error::Invalid("package record layout exceeds 32-bit size".into())
                    })?;
                align = align.max(field_align);
            }
            active.pop();
            (
                align_up(offset, align).ok_or_else(|| {
                    Error::Invalid("package record layout exceeds 32-bit size".into())
                })?,
                align,
            )
        }
        ValueType::Enum { module, name } => {
            let enumeration = interface
                .enums
                .iter()
                .find(|enumeration| enumeration.module == *module && enumeration.name == *name)
                .ok_or_else(|| {
                    Error::Invalid(format!("unresolved package enum '{module}::{name}'"))
                })?;
            (enumeration.size, enumeration.align)
        }
        ValueType::Unit => {
            return Err(Error::Invalid(
                "Unit cannot be stored in a package record".into(),
            ));
        }
    };
    Ok(layout)
}

fn validate_aggregate_cycles(interface: &PackageInterface) -> Result<(), Error> {
    fn visit(
        interface: &PackageInterface,
        module: &str,
        name: &str,
        active: &mut Vec<(String, String)>,
        done: &mut BTreeSet<(String, String)>,
    ) -> Result<(), Error> {
        let key = (module.to_owned(), name.to_owned());
        if active.contains(&key) {
            return Err(Error::Invalid(format!(
                "package aggregate '{}::{}' contains itself by value",
                module, name
            )));
        }
        if done.contains(&key) {
            return Ok(());
        }
        active.push(key.clone());
        if let Some(record) = interface
            .types
            .iter()
            .find(|record| record.module == module && record.name == name)
        {
            for field in &record.fields {
                visit_type(interface, &field.ty, active, done)?;
            }
        } else if let Some(enumeration) = interface
            .enums
            .iter()
            .find(|enumeration| enumeration.module == module && enumeration.name == name)
        {
            for field in enumeration
                .variants
                .iter()
                .flat_map(|variant| &variant.fields)
            {
                visit_type(interface, &field.ty, active, done)?;
            }
        }
        active.pop();
        done.insert(key);
        Ok(())
    }

    fn visit_type(
        interface: &PackageInterface,
        ty: &ValueType,
        active: &mut Vec<(String, String)>,
        done: &mut BTreeSet<(String, String)>,
    ) -> Result<(), Error> {
        match ty {
            ValueType::Record { module, name } | ValueType::Enum { module, name } => {
                visit(interface, module, name, active, done)
            }
            // List stores a descriptor, so recursion through it is not by-value.
            ValueType::List(_) => Ok(()),
            _ => Ok(()),
        }
    }

    let mut done = BTreeSet::new();
    for record in &interface.types {
        visit(
            interface,
            &record.module,
            &record.name,
            &mut Vec::new(),
            &mut done,
        )?;
    }
    for enumeration in &interface.enums {
        visit(
            interface,
            &enumeration.module,
            &enumeration.name,
            &mut Vec::new(),
            &mut done,
        )?;
    }
    Ok(())
}

impl PackageInterface {
    pub fn new(package: PackageIdentity, exports: Vec<PackageExport>) -> Result<Self, Error> {
        Self::new_with_types(package, exports, Vec::new(), Vec::new())
    }

    pub fn new_with_types(
        package: PackageIdentity,
        exports: Vec<PackageExport>,
        types: Vec<PackageType>,
        type_exports: Vec<PackageTypeExport>,
    ) -> Result<Self, Error> {
        Self::new_with_aggregates(package, exports, types, Vec::new(), type_exports)
    }

    pub fn new_with_aggregates(
        package: PackageIdentity,
        mut exports: Vec<PackageExport>,
        mut types: Vec<PackageType>,
        mut enums: Vec<PackageEnum>,
        mut type_exports: Vec<PackageTypeExport>,
    ) -> Result<Self, Error> {
        exports.sort_by(|left, right| left.alias.cmp(&right.alias));
        types.sort_by(|left, right| (&left.module, &left.name).cmp(&(&right.module, &right.name)));
        enums.sort_by(|left, right| (&left.module, &left.name).cmp(&(&right.module, &right.name)));
        type_exports.sort_by(|left, right| left.alias.cmp(&right.alias));
        let interface = Self {
            format_version: FORMAT_VERSION,
            package,
            exports,
            types,
            enums,
            type_exports,
        };
        interface.validate()?;
        Ok(interface)
    }

    pub fn validate(&self) -> Result<(), Error> {
        if !(OLDEST_FORMAT_VERSION..=FORMAT_VERSION).contains(&self.format_version) {
            return Err(Error::Invalid(format!(
                "unsupported package interface version {}; supported version is {FORMAT_VERSION}",
                self.format_version
            )));
        }
        if self.package.name.trim().is_empty() {
            return Err(Error::Invalid(
                "package interface has an empty package name".into(),
            ));
        }
        if self.format_version < 5
            && (!self.types.is_empty()
                || !self.type_exports.is_empty()
                || self.exports.iter().any(|export| {
                    export
                        .signature
                        .result
                        .as_ref()
                        .is_some_and(ValueType::contains_record)
                        || export
                            .signature
                            .parameters
                            .iter()
                            .any(|parameter| parameter.ty.contains_record())
                }))
        {
            return Err(Error::Invalid(
                "record signatures require package interface version 5".into(),
            ));
        }
        if self.format_version < 6
            && (!self.enums.is_empty()
                || self.type_exports.iter().any(|export| {
                    self.enums.iter().any(|enumeration| {
                        format!("{}::{}", enumeration.module, enumeration.name) == export.target
                            || enumeration.module.is_empty() && enumeration.name == export.target
                    })
                })
                || self.exports.iter().any(|export| {
                    export
                        .signature
                        .result
                        .as_ref()
                        .is_some_and(ValueType::contains_enum)
                        || export
                            .signature
                            .parameters
                            .iter()
                            .any(|parameter| parameter.ty.contains_enum())
                }))
        {
            return Err(Error::Invalid(
                "enum signatures require package interface version 6".into(),
            ));
        }
        if self.format_version < 7
            && (self
                .types
                .iter()
                .any(|record| record.fields.iter().any(|field| field.ty.contains_array()))
                || self.enums.iter().any(|enumeration| {
                    enumeration
                        .variants
                        .iter()
                        .flat_map(|variant| &variant.fields)
                        .any(|field| field.ty.contains_array())
                })
                || self.exports.iter().any(|export| {
                    export
                        .signature
                        .result
                        .as_ref()
                        .is_some_and(ValueType::contains_array)
                        || export
                            .signature
                            .parameters
                            .iter()
                            .any(|parameter| parameter.ty.contains_array())
                }))
        {
            return Err(Error::Invalid(
                "array signatures require package interface version 7".into(),
            ));
        }
        if self.format_version < 8
            && self.exports.iter().any(|export| {
                export
                    .signature
                    .result
                    .as_ref()
                    .is_some_and(|ty| matches!(ty, ValueType::BorrowedStringOption { .. }))
            })
        {
            return Err(Error::Invalid(
                "borrowed String results require package interface version 8".into(),
            ));
        }
        if self.format_version < 9
            && self.exports.iter().any(|export| {
                export
                    .signature
                    .result
                    .as_ref()
                    .is_some_and(|ty| matches!(ty, ValueType::BorrowedStringOptionChain { .. }))
            })
        {
            return Err(Error::Invalid(
                "nested borrowed String results require package interface version 9".into(),
            ));
        }
        if self.format_version < 10
            && (self.exports.iter().any(|export| {
                export
                    .signature
                    .result
                    .as_ref()
                    .is_some_and(|ty| matches!(ty, ValueType::BorrowedStringOptionRecord { .. }))
                    || export.signature.parameters.iter().any(|parameter| {
                        matches!(parameter.ty, ValueType::BorrowedStringOptionField { .. })
                    })
            }) || self.types.iter().any(|record| {
                record
                    .fields
                    .iter()
                    .any(|field| matches!(field.ty, ValueType::BorrowedStringOptionField { .. }))
            }))
        {
            return Err(Error::Invalid(
                "borrowed String record results require package interface version 10".into(),
            ));
        }
        if self.format_version < 11
            && self.exports.iter().any(|export| {
                export
                    .signature
                    .result
                    .as_ref()
                    .is_some_and(|ty| matches!(ty, ValueType::BorrowedStringOptionArray { .. }))
            })
        {
            return Err(Error::Invalid(
                "borrowed String array results require package interface version 11".into(),
            ));
        }
        if self.format_version < 12
            && self.exports.iter().any(|export| {
                export
                    .signature
                    .result
                    .as_ref()
                    .is_some_and(|ty| matches!(ty, ValueType::BorrowedStringOptionEnum { .. }))
            })
        {
            return Err(Error::Invalid(
                "borrowed String enum results require package interface version 12".into(),
            ));
        }
        if self
            .package
            .version
            .as_ref()
            .is_some_and(|version| version.trim().is_empty())
        {
            return Err(Error::Invalid(
                "package interface has an empty package version".into(),
            ));
        }
        let mut aliases = BTreeSet::new();
        let needs_package_bridge = self.exports.iter().any(|export| {
            export
                .signature
                .result
                .as_ref()
                .is_some_and(ValueType::has_owned_aggregate)
                || export.signature.parameters.iter().any(|parameter| {
                    parameter.ty.has_owned_aggregate() || parameter.access != ParameterAccess::Owned
                })
        });
        for export in &self.exports {
            if !identifier(&export.alias) || !aliases.insert(&export.alias) {
                return Err(Error::Invalid(format!(
                    "invalid or duplicate package export alias {:?}",
                    export.alias
                )));
            }
            if !definition_path(&export.target) {
                return Err(Error::Invalid(format!(
                    "package export '{}' has an invalid target {:?}",
                    export.alias, export.target
                )));
            }
            if needs_package_bridge
                && matches!(
                    export.alias.as_str(),
                    PACKAGE_MEMORY_EXPORT | PACKAGE_RELEASE_EXPORT | PACKAGE_RESERVE_EXPORT
                )
            {
                return Err(Error::Invalid(format!(
                    "package export alias '{}' is reserved for package ABI adaptation",
                    export.alias
                )));
            }
            if self.format_version < 2
                && export
                    .signature
                    .parameters
                    .iter()
                    .any(|parameter| parameter.ty == ValueType::Unit)
            {
                return Err(Error::Invalid(
                    "empty-tuple parameters require package interface version 2".into(),
                ));
            }
            if self.format_version < 3
                && (export
                    .signature
                    .result
                    .as_ref()
                    .is_some_and(ValueType::contains_string)
                    || export
                        .signature
                        .parameters
                        .iter()
                        .any(|parameter| parameter.ty.contains_string()))
            {
                return Err(Error::Invalid(
                    "String signatures require package interface version 3".into(),
                ));
            }
            if self.format_version < 4
                && (export
                    .signature
                    .result
                    .as_ref()
                    .is_some_and(ValueType::contains_list)
                    || export
                        .signature
                        .parameters
                        .iter()
                        .any(|parameter| parameter.ty.contains_list()))
            {
                return Err(Error::Invalid(
                    "List signatures require package interface version 4".into(),
                ));
            }
            if export
                .signature
                .result
                .as_ref()
                .is_some_and(|ty| !ty.validate_owned_value(0))
                || export
                    .signature
                    .parameters
                    .iter()
                    .any(|parameter| !parameter.ty.validate_owned_value(0))
            {
                return Err(Error::Invalid(
                    "package interface contains an unsupported or excessively nested owned type"
                        .into(),
                ));
            }
            if export.signature.parameters.iter().any(|parameter| {
                parameter.ty == ValueType::Unit && parameter.access != ParameterAccess::Owned
            }) {
                return Err(Error::Invalid(
                    "empty-tuple package parameters must be owned".into(),
                ));
            }
            if export
                .signature
                .parameters
                .iter()
                .any(|parameter| parameter.ty.borrowed_string_option().is_some())
            {
                return Err(Error::Invalid(
                    "borrowed String options are supported only as function results".into(),
                ));
            }
            if export.signature.parameters.iter().any(|parameter| {
                contains_borrowed_option_field(
                    &parameter.ty,
                    &self.types,
                    &self.enums,
                    &mut BTreeSet::new(),
                )
            }) || export.signature.result.as_ref().is_some_and(|ty| {
                ty.borrowed_string_record().is_none()
                    && ty.borrowed_string_array().is_none()
                    && ty.borrowed_string_enum().is_none()
                    && contains_borrowed_option_field(
                        ty,
                        &self.types,
                        &self.enums,
                        &mut BTreeSet::new(),
                    )
            }) {
                return Err(Error::Invalid(
                    "borrowed String Option fields require an explicitly sourced record result"
                        .into(),
                ));
            }
            if let Some((source_parameter, _depth)) = export
                .signature
                .result
                .as_ref()
                .and_then(ValueType::borrowed_string_option)
            {
                let Some(source) = export.signature.parameters.get(source_parameter as usize)
                else {
                    return Err(Error::Invalid(format!(
                        "borrowed String result of '{}' names a missing source parameter",
                        export.alias
                    )));
                };
                if source.ty != ValueType::String
                    || source.access == ParameterAccess::Owned
                    || export
                        .signature
                        .parameters
                        .iter()
                        .any(|parameter| parameter.ty.borrowed_string_option().is_some())
                {
                    return Err(Error::Invalid(format!(
                        "borrowed String result of '{}' requires a borrowed or shared String source parameter",
                        export.alias
                    )));
                }
            }
            if let Some((source_parameter, depth, module, name, path)) = export
                .signature
                .result
                .as_ref()
                .and_then(ValueType::borrowed_string_record)
            {
                let Some(source) = export.signature.parameters.get(source_parameter as usize)
                else {
                    return Err(Error::Invalid(format!(
                        "borrowed String record result of '{}' names a missing source parameter",
                        export.alias
                    )));
                };
                if source.ty != ValueType::String || source.access == ParameterAccess::Owned {
                    return Err(Error::Invalid(format!(
                        "borrowed String record result of '{}' requires a borrowed or shared String source parameter",
                        export.alias
                    )));
                }
                let field = borrowed_record_field(&self.types, module, name, path)?;
                if !matches!(field, ValueType::BorrowedStringOptionField { depth: field_depth } if *field_depth == depth)
                {
                    return Err(Error::Invalid(format!(
                        "borrowed String record result of '{}' has an invalid field path or Option depth",
                        export.alias
                    )));
                }
            }
            if let Some((source_parameter, depth, length)) = export
                .signature
                .result
                .as_ref()
                .and_then(ValueType::borrowed_string_array)
            {
                let Some(source) = export.signature.parameters.get(source_parameter as usize)
                else {
                    return Err(Error::Invalid(format!(
                        "borrowed String array result of '{}' names a missing source parameter",
                        export.alias
                    )));
                };
                if source.ty != ValueType::String
                    || source.access == ParameterAccess::Owned
                    || !(1..=32).contains(&depth)
                    || !(1..=u32::MAX / 12).contains(&length)
                    || export
                        .signature
                        .parameters
                        .iter()
                        .any(|parameter| parameter.ty.borrowed_string_option().is_some())
                {
                    return Err(Error::Invalid(format!(
                        "borrowed String array result of '{}' requires a borrowed/shared String source and a non-empty supported shape",
                        export.alias
                    )));
                }
            }
            if let Some((source_parameter, depth, module, name, variant_index, field_index)) =
                export
                    .signature
                    .result
                    .as_ref()
                    .and_then(ValueType::borrowed_string_enum)
            {
                let Some(source) = export.signature.parameters.get(source_parameter as usize)
                else {
                    return Err(Error::Invalid(format!(
                        "borrowed String enum result of '{}' names a missing source parameter",
                        export.alias
                    )));
                };
                if source.ty != ValueType::String
                    || source.access == ParameterAccess::Owned
                    || !(1..=32).contains(&depth)
                    || export
                        .signature
                        .parameters
                        .iter()
                        .any(|parameter| parameter.ty.borrowed_string_option().is_some())
                {
                    return Err(Error::Invalid(format!(
                        "borrowed String enum result of '{}' requires a borrowed/shared String source and a supported Option depth",
                        export.alias
                    )));
                }
                let enumeration = self
                    .enums
                    .iter()
                    .find(|enumeration| enumeration.module == module && enumeration.name == name)
                    .ok_or_else(|| {
                        Error::Invalid(format!(
                            "borrowed String enum result of '{}' names an unknown enum",
                            export.alias
                        ))
                    })?;
                let field = enumeration
                    .variants
                    .get(variant_index as usize)
                    .and_then(|variant| variant.fields.get(field_index as usize))
                    .ok_or_else(|| {
                        Error::Invalid(format!(
                            "borrowed String enum result of '{}' names an invalid variant payload",
                            export.alias
                        ))
                    })?;
                if !matches!(field.ty, ValueType::BorrowedStringOptionField { depth: field_depth } if field_depth == depth)
                {
                    return Err(Error::Invalid(format!("borrowed String enum result of '{}' has an invalid Option payload or depth", export.alias)));
                }
            }
        }
        self.validate_types()?;
        for export in &self.exports {
            let Some((_, depth, module, name, field_path)) = export
                .signature
                .result
                .as_ref()
                .and_then(ValueType::borrowed_string_record)
            else {
                continue;
            };
            let fields = borrowed_record_option_paths(&self.types, module, name)?;
            if fields.as_slice() != [(field_path.to_vec(), depth)] {
                return Err(Error::Invalid(format!(
                    "borrowed String record result of '{}' must identify its only borrowed Option field",
                    export.alias
                )));
            }
        }
        Ok(())
    }

    fn validate_types(&self) -> Result<(), Error> {
        let mut previous: Option<(&str, &str)> = None;
        let mut type_ids = BTreeSet::new();
        for record in &self.types {
            let key = (record.module.as_str(), record.name.as_str());
            if (!record.module.is_empty() && !definition_path(&record.module))
                || !identifier(&record.name)
                || previous.is_some_and(|prior| prior >= key)
                || !type_ids.insert(key)
            {
                return Err(Error::Invalid(format!(
                    "invalid, duplicate, or unsorted package record '{}::{}'",
                    record.module, record.name
                )));
            }
            previous = Some(key);
            if record.fields.is_empty() {
                return Err(Error::Invalid(format!(
                    "package record '{}::{}' has no fields",
                    record.module, record.name
                )));
            }
        }
        let mut previous_enum: Option<(&str, &str)> = None;
        for enumeration in &self.enums {
            let key = (enumeration.module.as_str(), enumeration.name.as_str());
            if (!enumeration.module.is_empty() && !definition_path(&enumeration.module))
                || !identifier(&enumeration.name)
                || previous_enum.is_some_and(|prior| prior >= key)
                || !type_ids.insert(key)
            {
                return Err(Error::Invalid(format!(
                    "invalid, duplicate, or unsorted package enum '{}::{}'",
                    enumeration.module, enumeration.name
                )));
            }
            previous_enum = Some(key);
            if enumeration.variants.is_empty() {
                return Err(Error::Invalid(format!(
                    "package enum '{}::{}' has no variants",
                    enumeration.module, enumeration.name
                )));
            }
        }
        for record in &self.types {
            let mut offset = 0u32;
            let mut align = 1u32;
            let mut names = BTreeSet::new();
            for field in &record.fields {
                if !identifier(&field.name) || !names.insert(field.name.as_str()) {
                    return Err(Error::Invalid(format!(
                        "record '{}::{}' has an invalid or duplicate field",
                        record.module, record.name
                    )));
                }
                let (size, field_align) = storage_layout_for(&field.ty, self, &mut Vec::new())?;
                offset = align_up(offset, field_align).ok_or_else(|| {
                    Error::Invalid("package record layout exceeds 32-bit size".into())
                })?;
                if field.offset != offset {
                    return Err(Error::Invalid(format!(
                        "record '{}::{}' field '{}' has a noncanonical offset",
                        record.module, record.name, field.name
                    )));
                }
                offset = offset.checked_add(size).ok_or_else(|| {
                    Error::Invalid("package record layout exceeds 32-bit size".into())
                })?;
                align = align.max(field_align);
            }
            let size = align_up(offset, align).ok_or_else(|| {
                Error::Invalid("package record layout exceeds 32-bit size".into())
            })?;
            if record.align != align || record.size != size {
                return Err(Error::Invalid(format!(
                    "record '{}::{}' has a noncanonical size or alignment",
                    record.module, record.name
                )));
            }
        }
        for enumeration in &self.enums {
            let expected_tag_size = match enumeration.variants.len() {
                1..=256 => 1,
                257..=65_536 => 2,
                _ => 4,
            };
            if enumeration.tag_size != expected_tag_size {
                return Err(Error::Invalid(format!(
                    "enum '{}::{}' has a noncanonical tag size",
                    enumeration.module, enumeration.name
                )));
            }
            let mut names = BTreeSet::new();
            let mut payload_align = 1u32;
            for variant in &enumeration.variants {
                if !identifier(&variant.name) || !names.insert(variant.name.as_str()) {
                    return Err(Error::Invalid(format!(
                        "enum '{}::{}' has an invalid or duplicate variant",
                        enumeration.module, enumeration.name
                    )));
                }
                for field in &variant.fields {
                    payload_align =
                        payload_align.max(storage_layout_for(&field.ty, self, &mut Vec::new())?.1);
                }
            }
            let payload_start = align_up(enumeration.tag_size, payload_align)
                .ok_or_else(|| Error::Invalid("package enum layout exceeds 32-bit size".into()))?;
            let mut maximum_end = payload_start;
            for variant in &enumeration.variants {
                let mut offset = payload_start;
                for field in &variant.fields {
                    let (size, field_align) = storage_layout_for(&field.ty, self, &mut Vec::new())?;
                    offset = align_up(offset, field_align).ok_or_else(|| {
                        Error::Invalid("package enum layout exceeds 32-bit size".into())
                    })?;
                    if field.offset != offset {
                        return Err(Error::Invalid(format!(
                            "enum '{}::{}' variant '{}' has a noncanonical payload offset",
                            enumeration.module, enumeration.name, variant.name
                        )));
                    }
                    offset = offset.checked_add(size).ok_or_else(|| {
                        Error::Invalid("package enum layout exceeds 32-bit size".into())
                    })?;
                }
                maximum_end = maximum_end.max(offset);
            }
            let align = payload_align.max(enumeration.tag_size);
            let size = align_up(maximum_end, align)
                .ok_or_else(|| Error::Invalid("package enum layout exceeds 32-bit size".into()))?;
            if enumeration.align != align || enumeration.size != size {
                return Err(Error::Invalid(format!(
                    "enum '{}::{}' has a noncanonical size or alignment",
                    enumeration.module, enumeration.name
                )));
            }
        }
        for record in &self.types {
            if record
                .fields
                .iter()
                .any(|field| !value_references_exist(&field.ty, &type_ids))
            {
                return Err(Error::Invalid(format!(
                    "record '{}::{}' refers to an absent package type",
                    record.module, record.name
                )));
            }
        }
        for export in &self.exports {
            if export
                .signature
                .result
                .as_ref()
                .is_some_and(|ty| !value_references_exist(ty, &type_ids))
                || export
                    .signature
                    .parameters
                    .iter()
                    .any(|parameter| !value_references_exist(&parameter.ty, &type_ids))
            {
                return Err(Error::Invalid(format!(
                    "package export '{}' refers to an absent package type",
                    export.alias
                )));
            }
        }
        let mut aliases = BTreeSet::new();
        for export in &self.type_exports {
            if !identifier(&export.alias)
                || !aliases.insert(export.alias.as_str())
                || !definition_path(&export.target)
                || !type_ids.contains(&split_record_path(&export.target))
            {
                return Err(Error::Invalid(format!(
                    "invalid or duplicate package type export alias {:?}",
                    export.alias
                )));
            }
        }
        for export in &self.exports {
            if (export
                .signature
                .result
                .as_ref()
                .is_some_and(|ty| ty.contains_enum())
                || export
                    .signature
                    .parameters
                    .iter()
                    .any(|parameter| parameter.ty.contains_enum()))
                && self.format_version < 6
            {
                return Err(Error::Invalid(
                    "enum signatures require package interface version 6".into(),
                ));
            }
        }
        let enum_type_exports = self.type_exports.iter().filter(|export| {
            let (module, name) = split_record_path(&export.target);
            self.enums
                .iter()
                .any(|enumeration| enumeration.module == module && enumeration.name == name)
        });
        for export in enum_type_exports {
            if !type_ids.contains(&split_record_path(&export.target)) {
                return Err(Error::Invalid(format!(
                    "enum type export '{}' does not resolve",
                    export.alias
                )));
            }
        }
        validate_aggregate_cycles(self)?;
        Ok(())
    }

    pub fn encode(&self) -> Result<Vec<u8>, Error> {
        let mut canonical = self.clone();
        canonical
            .exports
            .sort_by(|left, right| left.alias.cmp(&right.alias));
        canonical.validate()?;
        serde_json::to_vec(&canonical)
            .map_err(|error| Error::Invalid(format!("cannot encode package interface: {error}")))
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, Error> {
        let interface: Self = serde_json::from_slice(bytes)
            .map_err(|error| Error::Invalid(format!("invalid package interface: {error}")))?;
        interface.validate()?;
        if interface
            .exports
            .windows(2)
            .any(|pair| pair[0].alias >= pair[1].alias)
        {
            return Err(Error::Invalid(
                "package interface exports are not sorted uniquely by alias".into(),
            ));
        }
        if interface
            .types
            .windows(2)
            .any(|pair| (&pair[0].module, &pair[0].name) >= (&pair[1].module, &pair[1].name))
        {
            return Err(Error::Invalid(
                "package interface records are not sorted uniquely by canonical name".into(),
            ));
        }
        if interface
            .type_exports
            .windows(2)
            .any(|pair| pair[0].alias >= pair[1].alias)
        {
            return Err(Error::Invalid(
                "package interface type exports are not sorted uniquely by alias".into(),
            ));
        }
        Ok(interface)
    }

    pub fn append_to_wasm(&self, wasm: &[u8]) -> Result<Vec<u8>, Error> {
        if wasm.get(..8) != Some(b"\0asm\x01\0\0\0") {
            return Err(Error::Invalid(
                "cannot attach interface to invalid core Wasm".into(),
            ));
        }
        if !custom_sections(wasm, SECTION)?.is_empty() {
            return Err(Error::DuplicateSection);
        }
        Ok(append_custom_section(wasm, SECTION, &self.encode()?))
    }

    pub fn from_wasm(wasm: &[u8]) -> Result<Self, Error> {
        let mut sections = custom_sections(wasm, SECTION)?.into_iter();
        let Some(payload) = sections.next() else {
            return Err(Error::MissingSection);
        };
        if sections.next().is_some() {
            return Err(Error::DuplicateSection);
        }
        Self::decode(payload)
    }

    /// Check that the Wasm function exports match the signatures recorded by
    /// the metadata section. This detects stale or hand-edited interface
    /// metadata before a binary dependency is admitted to a graph.
    pub fn validate_wasm(&self, wasm: &[u8]) -> Result<(), Error> {
        self.validate()?;
        let types = wasmparser::Validator::new()
            .validate_all(wasm)
            .map_err(|error| Error::Invalid(format!("invalid core Wasm artifact: {error}")))?;
        let mut exports = Vec::new();
        for payload in wasmparser::Parser::new(0).parse_all(wasm) {
            if let wasmparser::Payload::ExportSection(section) = payload
                .map_err(|error| Error::Invalid(format!("invalid core Wasm artifact: {error}")))?
            {
                for export in section {
                    exports.push(export.map_err(|error| {
                        Error::Invalid(format!("invalid core Wasm export: {error}"))
                    })?);
                }
            }
        }
        let interface_aliases = self
            .exports
            .iter()
            .map(|export| export.alias.as_str())
            .collect::<BTreeSet<_>>();
        let mut wasm_function_aliases = BTreeSet::new();
        let mut wasm_export_names = BTreeSet::new();
        for export in &exports {
            if !wasm_export_names.insert(export.name) {
                return Err(Error::Invalid(format!(
                    "duplicate Wasm export name '{}'",
                    export.name
                )));
            }
            if export.kind != wasmparser::ExternalKind::Func {
                continue;
            }
            if !wasm_function_aliases.insert(export.name) {
                return Err(Error::Invalid(format!(
                    "duplicate Wasm function export '{}'",
                    export.name
                )));
            }
            if !interface_aliases.contains(export.name)
                && !matches!(export.name, PACKAGE_RELEASE_EXPORT | PACKAGE_RESERVE_EXPORT)
            {
                return Err(Error::Invalid(format!(
                    "Wasm function export '{}' is missing from the package interface",
                    export.name
                )));
            }
        }
        for interface_export in &self.exports {
            let mut matches = exports.iter().filter(|export| {
                export.name == interface_export.alias
                    && export.kind == wasmparser::ExternalKind::Func
            });
            let export = matches.next().ok_or_else(|| {
                Error::Invalid(format!(
                    "package interface export '{}' is absent from the Wasm function exports",
                    interface_export.alias
                ))
            })?;
            if matches.next().is_some() {
                return Err(Error::Invalid(format!(
                    "duplicate Wasm function export '{}'",
                    interface_export.alias
                )));
            }
            let type_id = types.as_ref().core_function_at(export.index);
            let function_type = types[type_id].unwrap_func();
            let mut expected_parameters = interface_export
                .signature
                .parameters
                .iter()
                .map(|parameter| match parameter.access {
                    ParameterAccess::Owned => wasm_type(parameter.ty.clone()),
                    ParameterAccess::Borrow | ParameterAccess::Share => wasmparser::ValType::I32,
                })
                .collect::<Vec<_>>();
            let owned_result = interface_export
                .signature
                .result
                .as_ref()
                .is_some_and(ValueType::is_owned_aggregate);
            if owned_result {
                // Memobits aggregate results use a caller-provided output cell.
                expected_parameters.push(wasmparser::ValType::I32);
                if interface_export
                    .signature
                    .result
                    .as_ref()
                    .is_some_and(|ty| {
                        ty.borrowed_string_option().is_some()
                            || ty.borrowed_string_record().is_some()
                            || ty.borrowed_string_array().is_some()
                            || ty.borrowed_string_enum().is_some()
                    })
                {
                    expected_parameters.push(wasmparser::ValType::I32);
                }
            }
            let expected_results = if owned_result {
                Vec::new()
            } else {
                interface_export
                    .signature
                    .result
                    .clone()
                    .map(wasm_type)
                    .into_iter()
                    .collect::<Vec<_>>()
            };
            if function_type.params() != expected_parameters
                || function_type.results() != expected_results
            {
                return Err(Error::Invalid(format!(
                    "package interface signature for '{}' does not match its Wasm export",
                    interface_export.alias
                )));
            }
        }
        if self.exports.iter().any(|export| {
            export
                .signature
                .result
                .as_ref()
                .is_some_and(ValueType::has_owned_aggregate)
                || export.signature.parameters.iter().any(|parameter| {
                    parameter.ty.has_owned_aggregate() || parameter.access != ParameterAccess::Owned
                })
        }) {
            validate_package_bridge_exports(&types, &exports)?;
        }
        Ok(())
    }
}

fn validate_package_bridge_exports(
    types: &wasmparser::types::Types,
    exports: &[wasmparser::Export<'_>],
) -> Result<(), Error> {
    let memory = exports.iter().find(|export| {
        export.name == PACKAGE_MEMORY_EXPORT && export.kind == wasmparser::ExternalKind::Memory
    });
    if memory.is_none() {
        return Err(Error::Invalid(format!(
            "package ABI signatures require the '{PACKAGE_MEMORY_EXPORT}' memory export"
        )));
    }
    for (name, expected_parameters, expected_results) in [
        (
            PACKAGE_RELEASE_EXPORT,
            vec![wasmparser::ValType::I32],
            vec![],
        ),
        (
            PACKAGE_RESERVE_EXPORT,
            vec![wasmparser::ValType::I32],
            vec![wasmparser::ValType::I32],
        ),
    ] {
        let mut matches = exports
            .iter()
            .filter(|export| export.name == name && export.kind == wasmparser::ExternalKind::Func);
        let export = matches.next().ok_or_else(|| {
            Error::Invalid(format!(
                "package ABI signatures require the '{name}' allocator export"
            ))
        })?;
        if matches.next().is_some() {
            return Err(Error::Invalid(format!(
                "duplicate package adapter export '{name}'"
            )));
        }
        let type_id = types.as_ref().core_function_at(export.index);
        let function_type = types[type_id].unwrap_func();
        if function_type.params() != expected_parameters
            || function_type.results() != expected_results
        {
            return Err(Error::Invalid(format!(
                "package ABI adapter export '{name}' has an invalid Wasm signature"
            )));
        }
    }
    Ok(())
}

/// Append a validated binary package as an embedded dependency module.
pub fn append_bundled_dependency(
    wasm: &[u8],
    module: &str,
    exports: &[String],
    dependency: &[u8],
) -> Result<Vec<u8>, Error> {
    if !module.starts_with("memobits:package:")
        || module["memobits:package:".len()..].trim().is_empty()
    {
        return Err(Error::Invalid(format!(
            "invalid bundled package module name {module:?}"
        )));
    }
    if wasm.get(..8) != Some(b"\0asm\x01\0\0\0") {
        return Err(Error::Invalid("invalid root core Wasm header".into()));
    }
    let interface = PackageInterface::from_wasm(dependency)?;
    interface.validate_wasm(dependency)?;
    if module != package_module_name(&interface.package) {
        return Err(Error::Invalid(format!(
            "bundled module name '{module}' does not match package identity"
        )));
    }
    let mut exports = exports.to_vec();
    exports.sort();
    if exports.windows(2).any(|pair| pair[0] == pair[1])
        || exports.iter().any(|alias| {
            !identifier(alias)
                || !interface
                    .exports
                    .iter()
                    .any(|interface_export| interface_export.alias == *alias)
        })
    {
        return Err(Error::Invalid(format!(
            "invalid selected exports for bundled dependency '{module}'"
        )));
    }
    let mut body = BUNDLE_FORMAT_VERSION.to_le_bytes().to_vec();
    write_leb(&mut body, module.len() as u32);
    body.extend_from_slice(module.as_bytes());
    write_leb(&mut body, exports.len() as u32);
    for export in exports {
        write_leb(&mut body, export.len() as u32);
        body.extend_from_slice(export.as_bytes());
    }
    write_leb(&mut body, dependency.len() as u32);
    body.extend_from_slice(dependency);
    Ok(append_custom_section(
        wasm,
        BUNDLED_DEPENDENCY_SECTION,
        &body,
    ))
}

/// Read and validate embedded dependency artifacts from a root Wasm module.
pub fn bundled_dependencies(wasm: &[u8]) -> Result<Vec<BundledDependency>, Error> {
    let mut dependencies = Vec::new();
    let mut names = BTreeSet::new();
    for payload in custom_sections(wasm, BUNDLED_DEPENDENCY_SECTION)? {
        let version = payload
            .get(..2)
            .ok_or_else(|| Error::Invalid("truncated bundled dependency header".into()))?;
        let version = u16::from_le_bytes([version[0], version[1]]);
        if version != BUNDLE_FORMAT_VERSION {
            return Err(Error::Invalid(format!(
                "unsupported bundled dependency format version {version}"
            )));
        }
        let mut rest = &payload[2..];
        let module_len = read_leb(&mut rest)? as usize;
        let module = rest
            .get(..module_len)
            .ok_or_else(|| Error::Invalid("truncated bundled dependency module name".into()))?;
        let module = std::str::from_utf8(module)
            .map_err(|_| Error::Invalid("invalid bundled dependency module name".into()))?
            .to_owned();
        if !module.starts_with("memobits:package:")
            || module["memobits:package:".len()..].trim().is_empty()
            || !names.insert(module.clone())
        {
            return Err(Error::Invalid(format!(
                "invalid or duplicate bundled dependency module {module:?}"
            )));
        }
        rest = &rest[module_len..];
        let export_count = read_leb(&mut rest)? as usize;
        let mut exports = Vec::with_capacity(export_count);
        for _ in 0..export_count {
            let export_len = read_leb(&mut rest)? as usize;
            let export = rest
                .get(..export_len)
                .ok_or_else(|| Error::Invalid("truncated bundled export name".into()))?;
            let export = std::str::from_utf8(export)
                .map_err(|_| Error::Invalid("invalid bundled export name".into()))?
                .to_owned();
            if !identifier(&export) || exports.last().is_some_and(|previous| previous >= &export) {
                return Err(Error::Invalid(
                    "bundled exports are invalid or not sorted uniquely".into(),
                ));
            }
            exports.push(export);
            rest = &rest[export_len..];
        }
        let wasm_len = read_leb(&mut rest)? as usize;
        let dependency_wasm = rest
            .get(..wasm_len)
            .ok_or_else(|| Error::Invalid("truncated bundled dependency artifact".into()))?;
        if rest.len() != wasm_len {
            return Err(Error::Invalid(
                "trailing bytes in bundled dependency section".into(),
            ));
        }
        let interface = PackageInterface::from_wasm(dependency_wasm)?;
        interface.validate_wasm(dependency_wasm)?;
        if module != package_module_name(&interface.package) {
            return Err(Error::Invalid(format!(
                "bundled module name '{module}' does not match package identity"
            )));
        }
        if exports.iter().any(|alias| {
            !interface
                .exports
                .iter()
                .any(|interface_export| interface_export.alias == *alias)
        }) {
            return Err(Error::Invalid(
                "bundled dependency selects an export absent from its interface".into(),
            ));
        }
        dependencies.push(BundledDependency {
            module,
            exports,
            wasm: dependency_wasm.to_vec(),
        });
    }
    dependencies.sort_by(|left, right| left.module.cmp(&right.module));
    Ok(dependencies)
}

fn package_module_name(package: &PackageIdentity) -> String {
    match &package.version {
        Some(version) => format!("memobits:package:{}@{version}", package.name),
        None => format!("memobits:package:{}", package.name),
    }
}

impl ValueType {
    pub fn borrowed_string_option(&self) -> Option<(u32, u32)> {
        match self {
            Self::BorrowedStringOption { source_parameter } => Some((*source_parameter, 1)),
            Self::BorrowedStringOptionChain {
                source_parameter,
                depth,
            } => Some((*source_parameter, *depth)),
            _ => None,
        }
    }

    pub fn borrowed_string_record(&self) -> Option<(u32, u32, &str, &str, &[u32])> {
        match self {
            Self::BorrowedStringOptionRecord {
                source_parameter,
                depth,
                module,
                name,
                field_path,
            } => Some((*source_parameter, *depth, module, name, field_path)),
            _ => None,
        }
    }

    pub fn borrowed_string_array(&self) -> Option<(u32, u32, u32)> {
        match self {
            Self::BorrowedStringOptionArray {
                source_parameter,
                depth,
                length,
            } => Some((*source_parameter, *depth, *length)),
            _ => None,
        }
    }

    pub fn borrowed_string_enum(&self) -> Option<(u32, u32, &str, &str, u32, u32)> {
        match self {
            Self::BorrowedStringOptionEnum {
                source_parameter,
                depth,
                module,
                name,
                variant_index,
                field_index,
            } => Some((
                *source_parameter,
                *depth,
                module,
                name,
                *variant_index,
                *field_index,
            )),
            _ => None,
        }
    }

    pub fn contains_string(&self) -> bool {
        matches!(
            self,
            Self::String
                | Self::BorrowedStringOption { .. }
                | Self::BorrowedStringOptionChain { .. }
                | Self::BorrowedStringOptionField { .. }
                | Self::BorrowedStringOptionRecord { .. }
                | Self::BorrowedStringOptionArray { .. }
                | Self::BorrowedStringOptionEnum { .. }
        ) || matches!(self, Self::List(element) | Self::Array { element, .. } if element.contains_string())
    }

    pub fn contains_list(&self) -> bool {
        matches!(self, Self::List(_))
            || matches!(self, Self::Array { element, .. } if element.contains_list())
    }

    pub fn contains_array(&self) -> bool {
        matches!(
            self,
            Self::Array { .. } | Self::BorrowedStringOptionArray { .. }
        ) || matches!(self, Self::List(element) if element.contains_array())
            || matches!(self, Self::Array { element, .. } if element.contains_array())
    }

    pub fn contains_record(&self) -> bool {
        matches!(
            self,
            Self::Record { .. } | Self::BorrowedStringOptionRecord { .. }
        ) || matches!(self, Self::List(element) | Self::Array { element, .. } if element.contains_record())
    }

    pub fn contains_enum(&self) -> bool {
        matches!(
            self,
            Self::Enum { .. } | Self::BorrowedStringOptionEnum { .. }
        ) || matches!(self, Self::List(element) | Self::Array { element, .. } if element.contains_enum())
    }

    pub fn is_owned_aggregate(&self) -> bool {
        matches!(
            self,
            Self::String
                | Self::List(_)
                | Self::Array { .. }
                | Self::Record { .. }
                | Self::Enum { .. }
                | Self::BorrowedStringOption { .. }
                | Self::BorrowedStringOptionChain { .. }
                | Self::BorrowedStringOptionRecord { .. }
                | Self::BorrowedStringOptionArray { .. }
                | Self::BorrowedStringOptionEnum { .. }
        )
    }

    fn has_owned_aggregate(&self) -> bool {
        self.is_owned_aggregate()
    }

    fn validate_owned_value(&self, depth: usize) -> bool {
        match self {
            Self::Unit => depth == 0,
            Self::String
            | Self::Bool
            | Self::Char
            | Self::I8
            | Self::I16
            | Self::I32
            | Self::I64
            | Self::U8
            | Self::U16
            | Self::U32
            | Self::U64
            | Self::F32
            | Self::F64 => true,
            Self::Record { module, name } => module_path(module) && identifier(name),
            Self::Enum { module, name } => module_path(module) && identifier(name),
            Self::BorrowedStringOption { .. } => depth == 0,
            Self::BorrowedStringOptionChain { depth: chain, .. } => {
                depth == 0 && (2..=32).contains(chain)
            }
            Self::BorrowedStringOptionField { depth: field_depth } => {
                depth < 32 && *field_depth == 1
            }
            Self::BorrowedStringOptionRecord {
                depth: result_depth,
                module,
                name,
                field_path,
                ..
            } => {
                depth == 0
                    && *result_depth == 1
                    && field_path.len() == 1
                    && module_path(module)
                    && identifier(name)
            }
            Self::BorrowedStringOptionArray {
                depth: array_depth,
                length,
                ..
            } => {
                depth == 0 && (1..=32).contains(array_depth) && (1..=u32::MAX / 12).contains(length)
            }
            Self::BorrowedStringOptionEnum {
                depth: enum_depth, ..
            } => depth == 0 && (1..=32).contains(enum_depth),
            Self::List(element) => {
                depth < 16
                    && !matches!(element.as_ref(), Self::Unit)
                    && element.validate_owned_value(depth + 1)
            }
            Self::Array { element, length } => {
                *length > 0 && depth < 32 && element.validate_owned_value(depth + 1)
            }
        }
    }
}

/// Engine-neutral access to one guest's linear memory and allocator exports.
/// The package ABI uses this to share validation, deep-copy, and cleanup rules
/// between Wasmi and Wasmtime.
pub trait GuestMemory {
    type Memory: Copy;
    type Allocator: Copy;

    fn data_size(&self, memory: Self::Memory) -> usize;
    fn read(&mut self, memory: Self::Memory, address: u32, bytes: &mut [u8]) -> Result<(), String>;
    fn write(&mut self, memory: Self::Memory, address: u32, bytes: &[u8]) -> Result<(), String>;
    fn reserve(
        &mut self,
        memory: Self::Memory,
        reserve: Self::Allocator,
        length: u32,
    ) -> Result<u32, String>;
    fn release(
        &mut self,
        memory: Self::Memory,
        release: Self::Allocator,
        block: u32,
    ) -> Result<(), String>;
}

#[derive(Clone, Copy)]
struct OwnedDescriptor {
    address: u32,
    length: u32,
    allocation: u32,
}

/// Copy one owned aggregate descriptor into memory owned by another package.
/// Allocations made before a validation or allocation failure are rolled back.
pub fn copy_owned_value<G: GuestMemory>(
    guest: &mut G,
    source_memory: G::Memory,
    source: u32,
    target_memory: G::Memory,
    target_reserve: G::Allocator,
    target_release: G::Allocator,
    target: u32,
    ty: &ValueType,
) -> Result<(), String> {
    copy_owned_value_with_types(
        guest,
        source_memory,
        source,
        target_memory,
        target_reserve,
        target_release,
        target,
        ty,
        &[],
    )
}

/// Copy an owned aggregate using the canonical record layouts in a package interface.
pub fn copy_owned_value_with_types<G: GuestMemory>(
    guest: &mut G,
    source_memory: G::Memory,
    source: u32,
    target_memory: G::Memory,
    target_reserve: G::Allocator,
    target_release: G::Allocator,
    target: u32,
    ty: &ValueType,
    types: &[PackageType],
) -> Result<(), String> {
    copy_owned_value_with_aggregates(
        guest,
        source_memory,
        source,
        target_memory,
        target_reserve,
        target_release,
        target,
        ty,
        types,
        &[],
    )
}

pub fn copy_owned_value_with_aggregates<G: GuestMemory>(
    guest: &mut G,
    source_memory: G::Memory,
    source: u32,
    target_memory: G::Memory,
    target_reserve: G::Allocator,
    target_release: G::Allocator,
    target: u32,
    ty: &ValueType,
    types: &[PackageType],
    enums: &[PackageEnum],
) -> Result<(), String> {
    let mut allocations = Vec::new();
    let result = copy_value_inner(
        guest,
        source_memory,
        source,
        target_memory,
        target_reserve,
        target_release,
        target,
        ty,
        types,
        enums,
        &mut allocations,
    );
    if let Err(error) = result {
        for block in allocations.into_iter().rev() {
            let _ = guest.release(target_memory, target_release, block);
        }
        return Err(error);
    }
    Ok(())
}

/// Copy a package argument between module memories. Scalars are copied inline;
/// owned aggregates use their recursive descriptors and canonical layouts.
pub fn copy_value_with_aggregates<G: GuestMemory>(
    guest: &mut G,
    source_memory: G::Memory,
    source: u32,
    target_memory: G::Memory,
    target_reserve: G::Allocator,
    target_release: G::Allocator,
    target: u32,
    ty: &ValueType,
    types: &[PackageType],
    enums: &[PackageEnum],
) -> Result<(), String> {
    if ty.is_owned_aggregate() {
        return copy_owned_value_with_aggregates(
            guest,
            source_memory,
            source,
            target_memory,
            target_reserve,
            target_release,
            target,
            ty,
            types,
            enums,
        );
    }
    let size = value_storage_size(ty, types, enums)?;
    validate_range(guest, source_memory, source, size)?;
    validate_range(guest, target_memory, target, size)?;
    let mut bytes = zeroed_bytes(size)?;
    guest.read(source_memory, source, &mut bytes)?;
    guest.write(target_memory, target, &bytes)
}

/// Release an owned aggregate and clear its descriptor in place.
pub fn release_owned_value<G: GuestMemory>(
    guest: &mut G,
    memory: G::Memory,
    pointer: u32,
    release: G::Allocator,
    ty: &ValueType,
) -> Result<(), String> {
    release_owned_value_with_types(guest, memory, pointer, release, ty, &[])
}

/// Release an owned aggregate using the canonical record layouts in a package interface.
pub fn release_owned_value_with_types<G: GuestMemory>(
    guest: &mut G,
    memory: G::Memory,
    pointer: u32,
    release: G::Allocator,
    ty: &ValueType,
    types: &[PackageType],
) -> Result<(), String> {
    release_owned_value_with_aggregates(guest, memory, pointer, release, ty, types, &[])
}

pub fn release_owned_value_with_aggregates<G: GuestMemory>(
    guest: &mut G,
    memory: G::Memory,
    pointer: u32,
    release: G::Allocator,
    ty: &ValueType,
    types: &[PackageType],
    enums: &[PackageEnum],
) -> Result<(), String> {
    match ty {
        ValueType::String => {
            let descriptor = read_owned_descriptor(guest, memory, pointer)?;
            if descriptor.allocation != 0 {
                guest.release(memory, release, descriptor.allocation)?;
            }
            guest.write(memory, pointer, &[0; 12])
        }
        ValueType::Array { element, length } => {
            let stride = element_stride(element, types, enums)?;
            let size = stride
                .checked_mul(*length)
                .ok_or("array byte length overflow")?;
            validate_range(guest, memory, pointer, size)?;
            for index in 0..*length {
                let child = pointer
                    .checked_add(
                        index
                            .checked_mul(stride)
                            .ok_or("array element offset overflow")?,
                    )
                    .ok_or("array element address overflow")?;
                if element.is_owned_aggregate() {
                    release_value_inner(guest, memory, child, release, element, types, enums)?;
                }
            }
            guest.write(memory, pointer, &zeroed_bytes(size)?)
        }
        ValueType::List(element) => {
            let descriptor = read_list_descriptor(guest, memory, pointer, element, types, enums)?;
            let stride = element_stride(element, types, enums)?;
            for index in 0..descriptor.length {
                let child = descriptor
                    .address
                    .checked_add(
                        index
                            .checked_mul(stride)
                            .ok_or("List element offset overflow")?,
                    )
                    .ok_or("List element address overflow")?;
                if element.is_owned_aggregate() {
                    release_value_inner(guest, memory, child, release, element, types, enums)?;
                }
            }
            if descriptor.allocation != 0 {
                guest.release(memory, release, descriptor.allocation)?;
            }
            guest.write(memory, pointer, &[0; 12])
        }
        ValueType::Record { .. } | ValueType::BorrowedStringOptionRecord { .. } => {
            release_record(guest, memory, pointer, release, ty, types, enums)
        }
        ValueType::Enum { .. } | ValueType::BorrowedStringOptionEnum { .. } => {
            release_enum(guest, memory, pointer, release, ty, types, enums)
        }
        _ => Err("package ABI cleanup expected an owned aggregate".into()),
    }
}

/// Convert the private `Option<borrow string>` result produced in a callee's
/// memory into the caller's frame representation. The view bytes stay in the
/// caller's original String; only the descriptor is written to caller-owned
/// storage. This keeps lexical loan ownership intact across package modules.
pub fn rehome_borrowed_string_option<G: GuestMemory>(
    guest: &mut G,
    callee_memory: G::Memory,
    callee_option: u32,
    callee_view: u32,
    callee_source: u32,
    caller_memory: G::Memory,
    caller_option: u32,
    caller_view: u32,
    caller_source: u32,
) -> Result<(), String> {
    rehome_borrowed_string_option_chain(
        guest,
        callee_memory,
        callee_option,
        callee_view,
        callee_source,
        caller_memory,
        caller_option,
        caller_view,
        caller_source,
        1,
    )
}

pub fn rehome_borrowed_string_option_chain<G: GuestMemory>(
    guest: &mut G,
    callee_memory: G::Memory,
    callee_option: u32,
    callee_view: u32,
    callee_source: u32,
    caller_memory: G::Memory,
    caller_option: u32,
    caller_view: u32,
    caller_source: u32,
    depth: u32,
) -> Result<(), String> {
    if !(1..=32).contains(&depth) {
        return Err("borrowed String option depth must be between 1 and 32".into());
    }
    let option_size = depth
        .checked_add(1)
        .and_then(|slots| slots.checked_mul(4))
        .ok_or("borrowed option size overflow")?;
    validate_range(guest, callee_memory, callee_option, option_size)?;
    validate_range(guest, callee_memory, callee_view, 12)?;
    validate_range(guest, callee_memory, callee_source, 12)?;
    validate_range(guest, caller_memory, caller_option, option_size)?;
    validate_range(guest, caller_memory, caller_view, 12)?;
    validate_range(guest, caller_memory, caller_source, 12)?;
    let mut option = zeroed_bytes(option_size)?;
    for level in 0..depth {
        let offset = level
            .checked_mul(4)
            .ok_or("borrowed option offset overflow")?;
        let mut tag = [0; 1];
        guest.read(
            callee_memory,
            callee_option
                .checked_add(offset)
                .ok_or("borrowed option address overflow")?,
            &mut tag,
        )?;
        match tag[0] {
            0 => option[offset as usize] = 0,
            1 => {
                option[offset as usize] = 1;
                guest.write(caller_memory, caller_view, &[0; 12])?;
                return guest.write(caller_memory, caller_option, &option);
            }
            _ => return Err("callee returned an invalid borrowed String option tag".into()),
        }
    }
    {
        let callee_address = read_u32_at(guest, callee_memory, callee_source)?;
        let callee_length = read_u32_at(
            guest,
            callee_memory,
            callee_source
                .checked_add(4)
                .ok_or("source descriptor overflow")?,
        )?;
        let view_address = read_u32_at(guest, callee_memory, callee_view)?;
        let view_length = read_u32_at(
            guest,
            callee_memory,
            callee_view
                .checked_add(4)
                .ok_or("view descriptor overflow")?,
        )?;
        let caller_address = read_u32_at(guest, caller_memory, caller_source)?;
        let caller_length = read_u32_at(
            guest,
            caller_memory,
            caller_source
                .checked_add(4)
                .ok_or("source descriptor overflow")?,
        )?;
        let offset = view_address
            .checked_sub(callee_address)
            .ok_or("borrowed String view precedes its source")?;
        if offset > callee_length
            || view_length > callee_length - offset
            || offset > caller_length
            || view_length > caller_length - offset
            || offset > u32::MAX - caller_address
        {
            return Err("borrowed String view exceeds its source range".into());
        }
        let caller_address = caller_address + offset;
        validate_range(guest, callee_memory, callee_address, callee_length)?;
        validate_range(guest, caller_memory, caller_address, view_length)?;
        let mut descriptor = [0; 12];
        descriptor[0..4].copy_from_slice(&caller_address.to_le_bytes());
        descriptor[4..8].copy_from_slice(&view_length.to_le_bytes());
        guest.write(caller_memory, caller_view, &descriptor)?;
        let descriptor_offset = depth
            .checked_mul(4)
            .ok_or("borrowed option descriptor offset overflow")?;
        option[descriptor_offset as usize..descriptor_offset as usize + 4]
            .copy_from_slice(&caller_view.to_le_bytes());
    }
    guest.write(caller_memory, caller_option, &option)
}

/// Re-home every Option element of a fixed borrowed-view array. The result
/// array and view-descriptor blocks use element order, so each view is copied
/// into the matching caller descriptor slot before the callee is cleaned up.
pub fn rehome_borrowed_string_option_array<G: GuestMemory>(
    guest: &mut G,
    callee_memory: G::Memory,
    callee_array: u32,
    callee_views: u32,
    callee_source: u32,
    caller_memory: G::Memory,
    caller_array: u32,
    caller_views: u32,
    caller_source: u32,
    depth: u32,
    length: u32,
) -> Result<(), String> {
    if !(1..=32).contains(&depth) || length == 0 {
        return Err(
            "borrowed String option arrays require a supported depth and non-zero length".into(),
        );
    }
    let element_size = depth
        .checked_add(1)
        .and_then(|slots| slots.checked_mul(4))
        .ok_or("borrowed option array element size overflow")?;
    let stride = align_up(element_size, 4).ok_or("borrowed option array stride overflow")?;
    let array_size = stride
        .checked_mul(length)
        .ok_or("borrowed option array size overflow")?;
    let views_size = length
        .checked_mul(12)
        .ok_or("borrowed view descriptor array size overflow")?;
    validate_range(guest, callee_memory, callee_array, array_size)?;
    validate_range(guest, callee_memory, callee_views, views_size)?;
    validate_range(guest, callee_memory, callee_source, 12)?;
    validate_range(guest, caller_memory, caller_array, array_size)?;
    validate_range(guest, caller_memory, caller_views, views_size)?;
    validate_range(guest, caller_memory, caller_source, 12)?;
    for index in 0..length {
        let element_offset = index
            .checked_mul(stride)
            .ok_or("borrowed option array element offset overflow")?;
        let view_offset = index
            .checked_mul(12)
            .ok_or("borrowed view descriptor offset overflow")?;
        rehome_borrowed_string_option_chain(
            guest,
            callee_memory,
            callee_array
                .checked_add(element_offset)
                .ok_or("callee borrowed option array address overflow")?,
            callee_views
                .checked_add(view_offset)
                .ok_or("callee borrowed view descriptor address overflow")?,
            callee_source,
            caller_memory,
            caller_array
                .checked_add(element_offset)
                .ok_or("caller borrowed option array address overflow")?,
            caller_views
                .checked_add(view_offset)
                .ok_or("caller borrowed view descriptor address overflow")?,
            caller_source,
            depth,
        )?;
    }
    Ok(())
}

pub fn rehome_borrowed_string_record_option_chain<G: GuestMemory>(
    guest: &mut G,
    callee_memory: G::Memory,
    callee_record: u32,
    callee_view: u32,
    callee_source: u32,
    caller_memory: G::Memory,
    caller_record: u32,
    caller_view: u32,
    caller_source: u32,
    types: &[PackageType],
    module: &str,
    name: &str,
    field_path: &[u32],
    depth: u32,
) -> Result<(), String> {
    let (offset, _) = borrowed_record_field_location(types, module, name, field_path)
        .map_err(|error| error.to_string())?;
    rehome_borrowed_string_option_chain(
        guest,
        callee_memory,
        callee_record
            .checked_add(offset)
            .ok_or("callee borrowed field address overflow")?,
        callee_view,
        callee_source,
        caller_memory,
        caller_record
            .checked_add(offset)
            .ok_or("caller borrowed field address overflow")?,
        caller_view,
        caller_source,
        depth,
    )
}

pub fn rehome_borrowed_string_enum_option_chain<G: GuestMemory>(
    guest: &mut G,
    callee_memory: G::Memory,
    callee_enum: u32,
    callee_view: u32,
    callee_source: u32,
    caller_memory: G::Memory,
    caller_enum: u32,
    caller_view: u32,
    caller_source: u32,
    enums: &[PackageEnum],
    module: &str,
    name: &str,
    variant_index: u32,
    field_index: u32,
    depth: u32,
) -> Result<(), String> {
    let enumeration = package_enum(enums, module, name)?;
    let field = enumeration
        .variants
        .get(variant_index as usize)
        .and_then(|variant| variant.fields.get(field_index as usize))
        .ok_or("borrowed String enum result payload is missing")?;
    if !matches!(field.ty, ValueType::BorrowedStringOptionField { depth: field_depth } if field_depth == depth)
    {
        return Err("borrowed String enum result payload has an invalid Option depth".into());
    }
    validate_range(guest, callee_memory, callee_enum, enumeration.size)?;
    validate_range(guest, caller_memory, caller_enum, enumeration.size)?;
    let (callee_tag, _) = enum_tag(guest, callee_memory, callee_enum, enumeration)?;
    let (caller_tag, _) = enum_tag(guest, caller_memory, caller_enum, enumeration)?;
    if callee_tag != caller_tag {
        return Err("borrowed String enum result copy changed its active variant".into());
    }
    if callee_tag != variant_index {
        return Ok(());
    }
    let callee_field = callee_enum
        .checked_add(field.offset)
        .ok_or("callee borrowed enum payload address overflow")?;
    let caller_field = caller_enum
        .checked_add(field.offset)
        .ok_or("caller borrowed enum payload address overflow")?;
    rehome_borrowed_string_option_chain(
        guest,
        callee_memory,
        callee_field,
        callee_view,
        callee_source,
        caller_memory,
        caller_field,
        caller_view,
        caller_source,
        depth,
    )
}

fn read_u32_at<G: GuestMemory>(
    guest: &mut G,
    memory: G::Memory,
    address: u32,
) -> Result<u32, String> {
    let mut bytes = [0; 4];
    guest.read(memory, address, &mut bytes)?;
    Ok(u32::from_le_bytes(bytes))
}

fn release_value_inner<G: GuestMemory>(
    guest: &mut G,
    memory: G::Memory,
    pointer: u32,
    release: G::Allocator,
    ty: &ValueType,
    types: &[PackageType],
    enums: &[PackageEnum],
) -> Result<(), String> {
    if ty.is_owned_aggregate() {
        release_owned_value_with_aggregates(guest, memory, pointer, release, ty, types, enums)
    } else {
        Ok(())
    }
}

fn copy_value_inner<G: GuestMemory>(
    guest: &mut G,
    source_memory: G::Memory,
    source: u32,
    target_memory: G::Memory,
    reserve: G::Allocator,
    release: G::Allocator,
    target: u32,
    ty: &ValueType,
    types: &[PackageType],
    enums: &[PackageEnum],
    allocations: &mut Vec<u32>,
) -> Result<(), String> {
    match ty {
        ValueType::String => {
            let descriptor = read_owned_descriptor(guest, source_memory, source)?;
            let mut bytes = zeroed_bytes(descriptor.length)?;
            guest.read(source_memory, descriptor.address, &mut bytes)?;
            std::str::from_utf8(&bytes).map_err(|_| "package String is not valid UTF-8")?;
            let block = guest.reserve(target_memory, reserve, descriptor.length)?;
            allocations.push(block);
            let address = block.checked_add(8).ok_or("String address overflow")?;
            guest.write(target_memory, address, &bytes)?;
            write_descriptor(
                guest,
                target_memory,
                target,
                OwnedDescriptor {
                    address,
                    length: descriptor.length,
                    allocation: block,
                },
            )
        }
        ValueType::List(element) => {
            let descriptor =
                read_list_descriptor(guest, source_memory, source, element, types, enums)?;
            let stride = element_stride(element, types, enums)?;
            let byte_length = descriptor
                .length
                .checked_mul(stride)
                .ok_or("List byte length overflow")?;
            if byte_length == 0 {
                return write_descriptor(
                    guest,
                    target_memory,
                    target,
                    OwnedDescriptor {
                        address: 0,
                        length: 0,
                        allocation: 0,
                    },
                );
            }
            let block = guest.reserve(target_memory, reserve, byte_length)?;
            allocations.push(block);
            let address = block.checked_add(8).ok_or("List data address overflow")?;
            write_descriptor(
                guest,
                target_memory,
                target,
                OwnedDescriptor {
                    address,
                    length: descriptor.length,
                    allocation: block,
                },
            )?;
            for index in 0..descriptor.length {
                let offset = index
                    .checked_mul(stride)
                    .ok_or("List element offset overflow")?;
                let source_element = descriptor
                    .address
                    .checked_add(offset)
                    .ok_or("List source address overflow")?;
                let target_element = address
                    .checked_add(offset)
                    .ok_or("List target address overflow")?;
                if element.is_owned_aggregate() {
                    copy_value_inner(
                        guest,
                        source_memory,
                        source_element,
                        target_memory,
                        reserve,
                        release,
                        target_element,
                        element,
                        types,
                        enums,
                        allocations,
                    )?;
                } else {
                    let mut value = vec![0; stride as usize];
                    guest.read(source_memory, source_element, &mut value)?;
                    guest.write(target_memory, target_element, &value)?;
                }
            }
            Ok(())
        }
        ValueType::Array { element, length } => {
            let stride = element_stride(element, types, enums)?;
            let size = stride
                .checked_mul(*length)
                .ok_or("array byte length overflow")?;
            validate_range(guest, source_memory, source, size)?;
            validate_range(guest, target_memory, target, size)?;
            for index in 0..*length {
                let offset = index
                    .checked_mul(stride)
                    .ok_or("array element offset overflow")?;
                let source_element = source
                    .checked_add(offset)
                    .ok_or("array source address overflow")?;
                let target_element = target
                    .checked_add(offset)
                    .ok_or("array target address overflow")?;
                if element.is_owned_aggregate() {
                    copy_value_inner(
                        guest,
                        source_memory,
                        source_element,
                        target_memory,
                        reserve,
                        release,
                        target_element,
                        element,
                        types,
                        enums,
                        allocations,
                    )?;
                } else {
                    let mut bytes = zeroed_bytes(stride)?;
                    guest.read(source_memory, source_element, &mut bytes)?;
                    guest.write(target_memory, target_element, &bytes)?;
                }
            }
            Ok(())
        }
        ValueType::Record { .. } | ValueType::BorrowedStringOptionRecord { .. } => copy_record(
            guest,
            source_memory,
            source,
            target_memory,
            reserve,
            release,
            target,
            ty,
            types,
            enums,
            allocations,
        ),
        ValueType::Enum { .. } | ValueType::BorrowedStringOptionEnum { .. } => copy_enum(
            guest,
            source_memory,
            source,
            target_memory,
            reserve,
            release,
            target,
            ty,
            types,
            enums,
            allocations,
        ),
        _ => Err("package ABI copy expected an owned aggregate".into()),
    }
}

fn read_owned_descriptor<G: GuestMemory>(
    guest: &mut G,
    memory: G::Memory,
    pointer: u32,
) -> Result<OwnedDescriptor, String> {
    let mut bytes = [0; 12];
    guest.read(memory, pointer, &mut bytes)?;
    let descriptor = OwnedDescriptor {
        address: u32::from_le_bytes(bytes[0..4].try_into().unwrap()),
        length: u32::from_le_bytes(bytes[4..8].try_into().unwrap()),
        allocation: u32::from_le_bytes(bytes[8..12].try_into().unwrap()),
    };
    if descriptor.allocation != 0 {
        validate_allocation(guest, memory, descriptor)?;
    }
    Ok(descriptor)
}

fn read_list_descriptor<G: GuestMemory>(
    guest: &mut G,
    memory: G::Memory,
    pointer: u32,
    element: &ValueType,
    types: &[PackageType],
    enums: &[PackageEnum],
) -> Result<OwnedDescriptor, String> {
    let descriptor = read_owned_descriptor(guest, memory, pointer)?;
    let byte_length = descriptor
        .length
        .checked_mul(element_stride(element, types, enums)?)
        .ok_or("List byte length overflow")?;
    if byte_length == 0 && descriptor.allocation == 0 {
        return Ok(descriptor);
    }
    if descriptor.allocation == 0
        || descriptor.address
            != descriptor
                .allocation
                .checked_add(8)
                .ok_or("List allocation overflow")?
    {
        return Err("List package allocation metadata is invalid".into());
    }
    let mut capacity = [0; 4];
    guest.read(memory, descriptor.allocation, &mut capacity)?;
    if u32::from_le_bytes(capacity) < byte_length {
        return Err("List package allocation is smaller than its contents".into());
    }
    validate_range(guest, memory, descriptor.address, byte_length)?;
    Ok(descriptor)
}

fn validate_allocation<G: GuestMemory>(
    guest: &mut G,
    memory: G::Memory,
    descriptor: OwnedDescriptor,
) -> Result<(), String> {
    if !descriptor.allocation.is_multiple_of(4)
        || descriptor.address
            != descriptor
                .allocation
                .checked_add(8)
                .ok_or("allocation address overflow")?
    {
        return Err("owned package allocation metadata is invalid".into());
    }
    let mut capacity = [0; 4];
    guest.read(memory, descriptor.allocation, &mut capacity)?;
    if u32::from_le_bytes(capacity) < descriptor.length {
        return Err("owned package allocation is smaller than its contents".into());
    }
    validate_range(guest, memory, descriptor.address, descriptor.length)?;
    Ok(())
}

fn validate_range<G: GuestMemory>(
    guest: &G,
    memory: G::Memory,
    address: u32,
    length: u32,
) -> Result<(), String> {
    let end = address
        .checked_add(length)
        .ok_or("package memory range overflow")?;
    if end as usize > guest.data_size(memory) {
        return Err("package memory range exceeds linear memory".into());
    }
    Ok(())
}

fn zeroed_bytes(length: u32) -> Result<Vec<u8>, String> {
    let mut bytes = Vec::new();
    bytes
        .try_reserve_exact(length as usize)
        .map_err(|error| format!("cannot allocate package bridge buffer: {error}"))?;
    bytes.resize(length as usize, 0);
    Ok(bytes)
}

fn write_descriptor<G: GuestMemory>(
    guest: &mut G,
    memory: G::Memory,
    pointer: u32,
    descriptor: OwnedDescriptor,
) -> Result<(), String> {
    let mut bytes = [0; 12];
    bytes[0..4].copy_from_slice(&descriptor.address.to_le_bytes());
    bytes[4..8].copy_from_slice(&descriptor.length.to_le_bytes());
    bytes[8..12].copy_from_slice(&descriptor.allocation.to_le_bytes());
    guest.write(memory, pointer, &bytes)
}

fn element_stride(
    ty: &ValueType,
    types: &[PackageType],
    enums: &[PackageEnum],
) -> Result<u32, String> {
    Ok(match ty {
        ValueType::Bool | ValueType::I8 | ValueType::U8 => 1,
        ValueType::I16 | ValueType::U16 => 2,
        ValueType::Char | ValueType::I32 | ValueType::U32 | ValueType::F32 => 4,
        ValueType::I64 | ValueType::U64 | ValueType::F64 => 8,
        ValueType::String | ValueType::List(_) => 12,
        ValueType::BorrowedStringOption { .. } | ValueType::BorrowedStringOptionChain { .. } => {
            return Err("borrowed String options cannot be List elements".into());
        }
        ValueType::BorrowedStringOptionField { .. } => {
            return Err("borrowed String option fields cannot be List elements".into());
        }
        ValueType::BorrowedStringOptionArray { .. } => {
            return Err("borrowed String option arrays cannot be List elements".into());
        }
        ValueType::BorrowedStringOptionEnum { .. } => {
            return Err("borrowed String option enum results cannot be List elements".into());
        }
        ValueType::Array { .. } => value_storage_size(ty, types, enums)?,
        ValueType::Record { module, name }
        | ValueType::BorrowedStringOptionRecord { module, name, .. } => {
            package_record(types, module, name)?.size
        }
        ValueType::Enum { module, name } => package_enum(enums, module, name)?.size,
        ValueType::Unit => return Err("List cannot contain Unit".into()),
    })
}

fn package_record<'a>(
    types: &'a [PackageType],
    module: &str,
    name: &str,
) -> Result<&'a PackageType, String> {
    types
        .iter()
        .find(|record| record.module == module && record.name == name)
        .ok_or_else(|| format!("package record layout '{module}::{name}' is missing"))
}

fn borrowed_record_field<'a>(
    types: &'a [PackageType],
    module: &str,
    name: &str,
    path: &[u32],
) -> Result<&'a ValueType, Error> {
    let mut record = package_record(types, module, name).map_err(Error::Invalid)?;
    let mut field_type = None;
    for (depth, index) in path.iter().enumerate() {
        let field = record.fields.get(*index as usize).ok_or_else(|| {
            Error::Invalid("borrowed String record field path is out of range".into())
        })?;
        field_type = Some(&field.ty);
        if depth + 1 != path.len() {
            let ValueType::Record { module, name } = &field.ty else {
                return Err(Error::Invalid(
                    "borrowed String record field path crosses a non-record field".into(),
                ));
            };
            record = package_record(types, module, name).map_err(Error::Invalid)?;
        }
    }
    field_type.ok_or_else(|| Error::Invalid("borrowed String record field path is empty".into()))
}

fn borrowed_record_field_location<'a>(
    types: &'a [PackageType],
    module: &str,
    name: &str,
    path: &[u32],
) -> Result<(u32, &'a ValueType), Error> {
    let mut record = package_record(types, module, name).map_err(Error::Invalid)?;
    let mut offset = 0u32;
    let mut field_type = None;
    for (depth, index) in path.iter().enumerate() {
        let field = record.fields.get(*index as usize).ok_or_else(|| {
            Error::Invalid("borrowed String record field path is out of range".into())
        })?;
        offset = offset
            .checked_add(field.offset)
            .ok_or_else(|| Error::Invalid("borrowed String field offset overflow".into()))?;
        field_type = Some(&field.ty);
        if depth + 1 != path.len() {
            let ValueType::Record { module, name } = &field.ty else {
                return Err(Error::Invalid(
                    "borrowed String record field path crosses a non-record field".into(),
                ));
            };
            record = package_record(types, module, name).map_err(Error::Invalid)?;
        }
    }
    Ok((
        offset,
        field_type
            .ok_or_else(|| Error::Invalid("borrowed String record field path is empty".into()))?,
    ))
}

fn borrowed_record_option_paths(
    types: &[PackageType],
    module: &str,
    name: &str,
) -> Result<Vec<(Vec<u32>, u32)>, Error> {
    fn visit(
        types: &[PackageType],
        module: &str,
        name: &str,
        prefix: &mut Vec<u32>,
        active: &mut BTreeSet<(String, String)>,
        output: &mut Vec<(Vec<u32>, u32)>,
    ) -> Result<(), Error> {
        let key = (module.to_owned(), name.to_owned());
        if !active.insert(key.clone()) {
            return Err(Error::Invalid("borrowed record result is recursive".into()));
        }
        let record = package_record(types, module, name).map_err(Error::Invalid)?;
        for (index, field) in record.fields.iter().enumerate() {
            prefix.push(index as u32);
            match &field.ty {
                ValueType::BorrowedStringOptionField { depth } => {
                    output.push((prefix.clone(), *depth));
                }
                ValueType::Record { module, name } => {
                    visit(types, module, name, prefix, active, output)?;
                }
                _ => {}
            }
            prefix.pop();
        }
        active.remove(&key);
        Ok(())
    }
    let mut output = Vec::new();
    visit(
        types,
        module,
        name,
        &mut Vec::new(),
        &mut BTreeSet::new(),
        &mut output,
    )?;
    Ok(output)
}

fn package_enum<'a>(
    enums: &'a [PackageEnum],
    module: &str,
    name: &str,
) -> Result<&'a PackageEnum, String> {
    enums
        .iter()
        .find(|enumeration| enumeration.module == module && enumeration.name == name)
        .ok_or_else(|| format!("package enum layout '{module}::{name}' is missing"))
}

pub fn value_storage_size(
    ty: &ValueType,
    types: &[PackageType],
    enums: &[PackageEnum],
) -> Result<u32, String> {
    Ok(match ty {
        ValueType::Bool | ValueType::I8 | ValueType::U8 => 1,
        ValueType::I16 | ValueType::U16 => 2,
        ValueType::Char | ValueType::I32 | ValueType::U32 | ValueType::F32 => 4,
        ValueType::I64 | ValueType::U64 | ValueType::F64 => 8,
        ValueType::String | ValueType::List(_) => 12,
        ValueType::BorrowedStringOption { .. } => 8,
        ValueType::BorrowedStringOptionChain { depth, .. } => depth
            .checked_add(1)
            .and_then(|slots| slots.checked_mul(4))
            .ok_or("borrowed option size overflow")?,
        ValueType::BorrowedStringOptionField { depth } => depth
            .checked_add(1)
            .and_then(|slots| slots.checked_mul(4))
            .ok_or("borrowed option field size overflow")?,
        ValueType::BorrowedStringOptionArray { depth, length, .. } => {
            let element_size = depth
                .checked_add(1)
                .and_then(|slots| slots.checked_mul(4))
                .ok_or("borrowed option array element size overflow")?;
            align_up(element_size, 4)
                .ok_or("borrowed option array stride overflow")?
                .checked_mul(*length)
                .ok_or("borrowed option array size overflow")?
        }
        ValueType::Array { element, length } => {
            let (element_size, element_align) = value_storage_layout(element, types, enums)?;
            align_up(element_size, element_align)
                .ok_or("array element stride overflow")?
                .checked_mul(*length)
                .ok_or("array byte length overflow")?
        }
        ValueType::Record { module, name }
        | ValueType::BorrowedStringOptionRecord { module, name, .. } => {
            package_record(types, module, name)?.size
        }
        ValueType::Enum { module, name }
        | ValueType::BorrowedStringOptionEnum { module, name, .. } => {
            package_enum(enums, module, name)?.size
        }
        ValueType::Unit => return Err("Unit has no package storage size".into()),
    })
}

fn value_storage_layout(
    ty: &ValueType,
    types: &[PackageType],
    enums: &[PackageEnum],
) -> Result<(u32, u32), String> {
    Ok(match ty {
        ValueType::Bool | ValueType::I8 | ValueType::U8 => (1, 1),
        ValueType::I16 | ValueType::U16 => (2, 2),
        ValueType::Char | ValueType::I32 | ValueType::U32 | ValueType::F32 => (4, 4),
        ValueType::I64 | ValueType::U64 | ValueType::F64 => (8, 8),
        ValueType::String | ValueType::List(_) => (12, 4),
        ValueType::BorrowedStringOption { .. } => (8, 4),
        ValueType::BorrowedStringOptionChain { depth, .. } => (
            depth
                .checked_add(1)
                .and_then(|slots| slots.checked_mul(4))
                .ok_or("borrowed option size overflow")?,
            4,
        ),
        ValueType::BorrowedStringOptionField { depth } => (
            depth
                .checked_add(1)
                .and_then(|slots| slots.checked_mul(4))
                .ok_or("borrowed option field size overflow")?,
            4,
        ),
        ValueType::BorrowedStringOptionArray { .. } => (value_storage_size(ty, types, enums)?, 4),
        ValueType::Array { .. } => {
            let size = value_storage_size(ty, types, enums)?;
            let (_, align) = value_storage_layout(
                match ty {
                    ValueType::Array { element, .. } => element,
                    _ => unreachable!(),
                },
                types,
                enums,
            )?;
            (size, align)
        }
        ValueType::Record { module, name }
        | ValueType::BorrowedStringOptionRecord { module, name, .. } => {
            let record = package_record(types, module, name)?;
            (record.size, record.align)
        }
        ValueType::Enum { module, name }
        | ValueType::BorrowedStringOptionEnum { module, name, .. } => {
            let enumeration = package_enum(enums, module, name)?;
            (enumeration.size, enumeration.align)
        }
        ValueType::Unit => return Err("Unit has no package storage layout".into()),
    })
}

fn copy_record<G: GuestMemory>(
    guest: &mut G,
    source_memory: G::Memory,
    source: u32,
    target_memory: G::Memory,
    reserve: G::Allocator,
    release: G::Allocator,
    target: u32,
    ty: &ValueType,
    types: &[PackageType],
    enums: &[PackageEnum],
    allocations: &mut Vec<u32>,
) -> Result<(), String> {
    let (module, name) = match ty {
        ValueType::Record { module, name }
        | ValueType::BorrowedStringOptionRecord { module, name, .. } => (module, name),
        _ => return Err("record copy requires a record type".into()),
    };
    let record = package_record(types, module, name)?;
    validate_range(guest, source_memory, source, record.size)?;
    validate_range(guest, target_memory, target, record.size)?;
    for field in &record.fields {
        let source_field = source
            .checked_add(field.offset)
            .ok_or("record field source address overflow")?;
        let target_field = target
            .checked_add(field.offset)
            .ok_or("record field target address overflow")?;
        if field.ty.is_owned_aggregate() {
            copy_value_inner(
                guest,
                source_memory,
                source_field,
                target_memory,
                reserve,
                release,
                target_field,
                &field.ty,
                types,
                enums,
                allocations,
            )?;
        } else {
            let size = value_storage_size(&field.ty, types, enums)?;
            let mut value = zeroed_bytes(size)?;
            guest.read(source_memory, source_field, &mut value)?;
            guest.write(target_memory, target_field, &value)?;
        }
    }
    Ok(())
}

fn release_record<G: GuestMemory>(
    guest: &mut G,
    memory: G::Memory,
    pointer: u32,
    release: G::Allocator,
    ty: &ValueType,
    types: &[PackageType],
    enums: &[PackageEnum],
) -> Result<(), String> {
    let (module, name) = match ty {
        ValueType::Record { module, name }
        | ValueType::BorrowedStringOptionRecord { module, name, .. } => (module, name),
        _ => return Err("record cleanup requires a record type".into()),
    };
    let record = package_record(types, module, name)?;
    validate_range(guest, memory, pointer, record.size)?;
    for field in &record.fields {
        if field.ty.is_owned_aggregate() {
            let child = pointer
                .checked_add(field.offset)
                .ok_or("record field address overflow")?;
            release_value_inner(guest, memory, child, release, &field.ty, types, enums)?;
        }
    }
    guest.write(memory, pointer, &zeroed_bytes(record.size)?)
}

fn enum_tag<G: GuestMemory>(
    guest: &mut G,
    memory: G::Memory,
    pointer: u32,
    enumeration: &PackageEnum,
) -> Result<(u32, Vec<u8>), String> {
    let mut bytes = zeroed_bytes(enumeration.tag_size)?;
    guest.read(memory, pointer, &mut bytes)?;
    let mut tag = [0; 4];
    tag[..bytes.len()].copy_from_slice(&bytes);
    let tag = u32::from_le_bytes(tag);
    if tag as usize >= enumeration.variants.len() {
        return Err(format!(
            "package enum '{}::{}' has an invalid variant tag",
            enumeration.module, enumeration.name
        ));
    }
    Ok((tag, bytes))
}

fn copy_enum<G: GuestMemory>(
    guest: &mut G,
    source_memory: G::Memory,
    source: u32,
    target_memory: G::Memory,
    reserve: G::Allocator,
    release: G::Allocator,
    target: u32,
    ty: &ValueType,
    types: &[PackageType],
    enums: &[PackageEnum],
    allocations: &mut Vec<u32>,
) -> Result<(), String> {
    let (module, name) = match ty {
        ValueType::Enum { module, name }
        | ValueType::BorrowedStringOptionEnum { module, name, .. } => (module, name),
        _ => return Err("enum copy requires an enum type".into()),
    };
    let enumeration = package_enum(enums, module, name)?;
    validate_range(guest, source_memory, source, enumeration.size)?;
    validate_range(guest, target_memory, target, enumeration.size)?;
    let (tag, tag_bytes) = enum_tag(guest, source_memory, source, enumeration)?;
    guest.write(target_memory, target, &tag_bytes)?;
    let variant = &enumeration.variants[tag as usize];
    for field in &variant.fields {
        let source_field = source
            .checked_add(field.offset)
            .ok_or("enum payload source address overflow")?;
        let target_field = target
            .checked_add(field.offset)
            .ok_or("enum payload target address overflow")?;
        if field.ty.is_owned_aggregate() {
            copy_value_inner(
                guest,
                source_memory,
                source_field,
                target_memory,
                reserve,
                release,
                target_field,
                &field.ty,
                types,
                enums,
                allocations,
            )?;
        } else {
            let size = value_storage_size(&field.ty, types, enums)?;
            let mut bytes = zeroed_bytes(size)?;
            guest.read(source_memory, source_field, &mut bytes)?;
            guest.write(target_memory, target_field, &bytes)?;
        }
    }
    Ok(())
}

fn release_enum<G: GuestMemory>(
    guest: &mut G,
    memory: G::Memory,
    pointer: u32,
    release: G::Allocator,
    ty: &ValueType,
    types: &[PackageType],
    enums: &[PackageEnum],
) -> Result<(), String> {
    let (module, name) = match ty {
        ValueType::Enum { module, name }
        | ValueType::BorrowedStringOptionEnum { module, name, .. } => (module, name),
        _ => return Err("enum cleanup requires an enum type".into()),
    };
    let enumeration = package_enum(enums, module, name)?;
    validate_range(guest, memory, pointer, enumeration.size)?;
    let (tag, _) = enum_tag(guest, memory, pointer, enumeration)?;
    for field in &enumeration.variants[tag as usize].fields {
        if field.ty.is_owned_aggregate() {
            let child = pointer
                .checked_add(field.offset)
                .ok_or("enum payload address overflow")?;
            release_value_inner(guest, memory, child, release, &field.ty, types, enums)?;
        }
    }
    guest.write(memory, pointer, &zeroed_bytes(enumeration.size)?)
}

fn wasm_type(ty: ValueType) -> wasmparser::ValType {
    use wasmparser::ValType;
    match ty {
        ValueType::Unit
        | ValueType::String
        | ValueType::List(_)
        | ValueType::Array { .. }
        | ValueType::Record { .. }
        | ValueType::Enum { .. }
        | ValueType::BorrowedStringOption { .. }
        | ValueType::BorrowedStringOptionChain { .. }
        | ValueType::BorrowedStringOptionField { .. }
        | ValueType::BorrowedStringOptionRecord { .. }
        | ValueType::BorrowedStringOptionArray { .. }
        | ValueType::BorrowedStringOptionEnum { .. }
        | ValueType::Bool
        | ValueType::Char
        | ValueType::I8
        | ValueType::I16
        | ValueType::I32
        | ValueType::U8
        | ValueType::U16
        | ValueType::U32 => ValType::I32,
        ValueType::I64 | ValueType::U64 => ValType::I64,
        ValueType::F32 => ValType::F32,
        ValueType::F64 => ValType::F64,
    }
}

fn identifier(value: &str) -> bool {
    let mut chars = value.chars();
    matches!(chars.next(), Some(ch) if ch.is_ascii_alphabetic() || ch == '_')
        && chars.all(|ch| ch.is_ascii_alphanumeric() || ch == '_')
}

fn definition_path(value: &str) -> bool {
    !value.is_empty() && value.split("::").all(identifier)
}

fn custom_sections<'a>(wasm: &'a [u8], wanted: &str) -> Result<Vec<&'a [u8]>, Error> {
    if wasm.get(..8) != Some(b"\0asm\x01\0\0\0") {
        return Err(Error::Invalid("invalid core Wasm header".into()));
    }
    let mut rest = &wasm[8..];
    let mut found = Vec::new();
    while !rest.is_empty() {
        let section_id = rest[0];
        rest = &rest[1..];
        let size = read_leb(&mut rest)? as usize;
        let payload = rest
            .get(..size)
            .ok_or_else(|| Error::Invalid("truncated Wasm section".into()))?;
        rest = &rest[size..];
        if section_id != 0 {
            continue;
        }
        let mut custom = payload;
        let name_len = read_leb(&mut custom)? as usize;
        let name = custom
            .get(..name_len)
            .ok_or_else(|| Error::Invalid("truncated Wasm custom section name".into()))?;
        let name = std::str::from_utf8(name)
            .map_err(|_| Error::Invalid("invalid Wasm custom section name".into()))?;
        if name == wanted {
            found.push(&custom[name_len..]);
        }
    }
    Ok(found)
}

fn append_custom_section(wasm: &[u8], name: &str, payload: &[u8]) -> Vec<u8> {
    let mut body = Vec::new();
    write_leb(&mut body, name.len() as u32);
    body.extend_from_slice(name.as_bytes());
    body.extend_from_slice(payload);
    let mut result = wasm.to_vec();
    result.push(0);
    write_leb(&mut result, body.len() as u32);
    result.extend_from_slice(&body);
    result
}

fn read_leb(input: &mut &[u8]) -> Result<u32, Error> {
    let mut result = 0u32;
    for shift in (0..35).step_by(7) {
        let (&byte, tail) = input
            .split_first()
            .ok_or_else(|| Error::Invalid("truncated Wasm LEB128 integer".into()))?;
        *input = tail;
        if shift == 28 && byte & 0xf0 != 0 {
            return Err(Error::Invalid("overflowing Wasm LEB128 integer".into()));
        }
        result |= u32::from(byte & 0x7f) << shift;
        if byte & 0x80 == 0 {
            return Ok(result);
        }
    }
    Err(Error::Invalid("overflowing Wasm LEB128 integer".into()))
}

fn write_leb(output: &mut Vec<u8>, mut value: u32) {
    loop {
        let mut byte = (value & 0x7f) as u8;
        value >>= 7;
        if value != 0 {
            byte |= 0x80;
        }
        output.push(byte);
        if value == 0 {
            break;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    struct Guest([Vec<u8>; 2]);

    impl GuestMemory for Guest {
        type Memory = usize;
        type Allocator = ();

        fn data_size(&self, memory: Self::Memory) -> usize {
            self.0[memory].len()
        }

        fn read(
            &mut self,
            memory: Self::Memory,
            address: u32,
            bytes: &mut [u8],
        ) -> Result<(), String> {
            let start = address as usize;
            bytes.copy_from_slice(
                self.0[memory]
                    .get(start..start + bytes.len())
                    .ok_or("read outside mock memory")?,
            );
            Ok(())
        }

        fn write(
            &mut self,
            memory: Self::Memory,
            address: u32,
            bytes: &[u8],
        ) -> Result<(), String> {
            let start = address as usize;
            self.0[memory]
                .get_mut(start..start + bytes.len())
                .ok_or("write outside mock memory")?
                .copy_from_slice(bytes);
            Ok(())
        }

        fn reserve(
            &mut self,
            memory: Self::Memory,
            _reserve: Self::Allocator,
            length: u32,
        ) -> Result<u32, String> {
            let bytes = &mut self.0[memory];
            let block = u32::try_from(bytes.len()).map_err(|_| "mock memory too large")?;
            bytes.resize(bytes.len() + length as usize + 8, 0);
            bytes[block as usize..block as usize + 4].copy_from_slice(&length.to_le_bytes());
            Ok(block)
        }

        fn release(
            &mut self,
            _memory: Self::Memory,
            _release: Self::Allocator,
            _block: u32,
        ) -> Result<(), String> {
            Ok(())
        }
    }

    #[test]
    fn borrowed_string_option_rehomes_its_view_into_the_callers_source() {
        let mut guest = Guest([vec![0; 128], vec![0; 128]]);
        let put_u32 = |memory: &mut [u8], address: usize, value: u32| {
            memory[address..address + 4].copy_from_slice(&value.to_le_bytes());
        };
        // Callee's copied String begins at 80. Its returned view is bytes 4..7.
        put_u32(&mut guest.0[0], 16, 80);
        put_u32(&mut guest.0[0], 20, 10);
        put_u32(&mut guest.0[0], 32, 84);
        put_u32(&mut guest.0[0], 36, 3);
        guest.0[0][48] = 0;
        put_u32(&mut guest.0[0], 52, 32);
        // Caller has the original String at 90 and gives the bridge a view cell.
        put_u32(&mut guest.0[1], 16, 90);
        put_u32(&mut guest.0[1], 20, 10);

        rehome_borrowed_string_option(&mut guest, 0, 48, 32, 16, 1, 48, 64, 16).unwrap();

        assert_eq!(guest.0[1][48], 0);
        assert_eq!(
            u32::from_le_bytes(guest.0[1][52..56].try_into().unwrap()),
            64
        );
        assert_eq!(
            u32::from_le_bytes(guest.0[1][64..68].try_into().unwrap()),
            94
        );
        assert_eq!(
            u32::from_le_bytes(guest.0[1][68..72].try_into().unwrap()),
            3
        );
        assert_eq!(
            u32::from_le_bytes(guest.0[1][72..76].try_into().unwrap()),
            0
        );

        guest.0[0][48] = 1;
        rehome_borrowed_string_option(&mut guest, 0, 48, 32, 16, 1, 80, 96, 16).unwrap();
        assert_eq!(guest.0[1][80], 1);
        assert_eq!(&guest.0[1][84..88], &[0; 4]);
        assert_eq!(&guest.0[1][96..108], &[0; 12]);
    }

    #[test]
    fn nested_borrowed_string_option_rehomes_each_option_tag() {
        let mut guest = Guest([vec![0; 128], vec![0; 128]]);
        let put_u32 = |memory: &mut [u8], address: usize, value: u32| {
            memory[address..address + 4].copy_from_slice(&value.to_le_bytes());
        };
        put_u32(&mut guest.0[0], 16, 80);
        put_u32(&mut guest.0[0], 20, 10);
        put_u32(&mut guest.0[0], 32, 84);
        put_u32(&mut guest.0[0], 36, 3);
        guest.0[0][48] = 0;
        guest.0[0][52] = 0;
        put_u32(&mut guest.0[0], 56, 32);
        put_u32(&mut guest.0[1], 16, 90);
        put_u32(&mut guest.0[1], 20, 10);

        rehome_borrowed_string_option_chain(&mut guest, 0, 48, 32, 16, 1, 48, 64, 16, 2).unwrap();
        assert_eq!(&guest.0[1][48..56], &[0, 0, 0, 0, 0, 0, 0, 0]);
        assert_eq!(
            u32::from_le_bytes(guest.0[1][56..60].try_into().unwrap()),
            64
        );
        assert_eq!(
            u32::from_le_bytes(guest.0[1][64..68].try_into().unwrap()),
            94
        );
        assert_eq!(
            u32::from_le_bytes(guest.0[1][68..72].try_into().unwrap()),
            3
        );

        guest.0[0][52] = 1;
        rehome_borrowed_string_option_chain(&mut guest, 0, 48, 32, 16, 1, 80, 96, 16, 2).unwrap();
        assert_eq!(&guest.0[1][80..88], &[0, 0, 0, 0, 1, 0, 0, 0]);
        assert_eq!(&guest.0[1][96..108], &[0; 12]);

        guest.0[0][48] = 1;
        rehome_borrowed_string_option_chain(&mut guest, 0, 48, 32, 16, 1, 48, 64, 16, 2).unwrap();
        assert_eq!(&guest.0[1][48..56], &[1, 0, 0, 0, 0, 0, 0, 0]);
        assert_eq!(&guest.0[1][64..76], &[0; 12]);
    }

    fn sample() -> PackageInterface {
        PackageInterface::new(
            PackageIdentity {
                name: "math".into(),
                version: Some("1.2.3".into()),
            },
            vec![PackageExport {
                alias: "add".into(),
                target: "ops::add".into(),
                signature: FunctionSignature {
                    parameters: vec![
                        Parameter {
                            access: ParameterAccess::Owned,
                            ty: ValueType::I32,
                        },
                        Parameter {
                            access: ParameterAccess::Borrow,
                            ty: ValueType::U32,
                        },
                    ],
                    result: Some(ValueType::I64),
                },
            }],
        )
        .unwrap()
    }

    #[test]
    fn borrowed_string_results_have_a_versioned_source_parameter() {
        let interface = PackageInterface::new(
            PackageIdentity {
                name: "borrowed_text".into(),
                version: None,
            },
            vec![PackageExport {
                alias: "prefix".into(),
                target: "api::prefix".into(),
                signature: FunctionSignature {
                    parameters: vec![Parameter {
                        access: ParameterAccess::Borrow,
                        ty: ValueType::String,
                    }],
                    result: Some(ValueType::BorrowedStringOption {
                        source_parameter: 0,
                    }),
                },
            }],
        )
        .unwrap();
        assert_eq!(interface.format_version, FORMAT_VERSION);
        assert_eq!(
            value_storage_size(
                interface.exports[0].signature.result.as_ref().unwrap(),
                &[],
                &[]
            )
            .unwrap(),
            8
        );
        assert_eq!(
            PackageInterface::decode(&interface.encode().unwrap()).unwrap(),
            interface
        );

        let mut legacy = interface.clone();
        legacy.format_version = 7;
        assert!(legacy
            .validate()
            .unwrap_err()
            .to_string()
            .contains("version 8"));

        let mut invalid_source = interface.clone();
        if let Some(ValueType::BorrowedStringOption { source_parameter }) =
            invalid_source.exports[0].signature.result.as_mut()
        {
            *source_parameter = 1;
        }
        assert!(invalid_source.validate().is_err());
    }

    #[test]
    fn nested_borrowed_string_results_require_v9_and_have_depth_sized_storage() {
        let interface = PackageInterface::new(
            PackageIdentity {
                name: "borrowed_text".into(),
                version: None,
            },
            vec![PackageExport {
                alias: "prefix".into(),
                target: "api::prefix".into(),
                signature: FunctionSignature {
                    parameters: vec![Parameter {
                        access: ParameterAccess::Borrow,
                        ty: ValueType::String,
                    }],
                    result: Some(ValueType::BorrowedStringOptionChain {
                        source_parameter: 0,
                        depth: 2,
                    }),
                },
            }],
        )
        .unwrap();
        assert_eq!(interface.format_version, FORMAT_VERSION);
        assert_eq!(
            value_storage_size(
                interface.exports[0].signature.result.as_ref().unwrap(),
                &[],
                &[]
            )
            .unwrap(),
            12
        );
        assert_eq!(
            PackageInterface::decode(&interface.encode().unwrap()).unwrap(),
            interface
        );

        let mut legacy = interface.clone();
        legacy.format_version = 8;
        assert!(legacy
            .validate()
            .unwrap_err()
            .to_string()
            .contains("version 9"));

        let mut excessive = interface;
        if let Some(ValueType::BorrowedStringOptionChain { depth, .. }) =
            excessive.exports[0].signature.result.as_mut()
        {
            *depth = 33;
        }
        assert!(excessive.validate().is_err());
    }

    #[test]
    fn borrowed_string_record_results_require_v10_and_validate_the_field_path() {
        let mut interface = PackageInterface::new_with_types(
            PackageIdentity {
                name: "borrowed_text".into(),
                version: None,
            },
            vec![PackageExport {
                alias: "view".into(),
                target: "api::view".into(),
                signature: FunctionSignature {
                    parameters: vec![Parameter {
                        access: ParameterAccess::Borrow,
                        ty: ValueType::String,
                    }],
                    result: Some(ValueType::BorrowedStringOptionRecord {
                        source_parameter: 0,
                        depth: 1,
                        module: "api".into(),
                        name: "Envelope".into(),
                        field_path: vec![0],
                    }),
                },
            }],
            vec![PackageType {
                module: "api".into(),
                name: "Envelope".into(),
                size: 12,
                align: 4,
                fields: vec![
                    RecordField {
                        name: "snippet".into(),
                        public: true,
                        offset: 0,
                        ty: ValueType::BorrowedStringOptionField { depth: 1 },
                    },
                    RecordField {
                        name: "length".into(),
                        public: true,
                        offset: 8,
                        ty: ValueType::U32,
                    },
                ],
            }],
            vec![],
        )
        .unwrap();
        interface.format_version = 10;
        interface.validate().unwrap();
        assert_eq!(interface.format_version, 10);
        assert_eq!(
            PackageInterface::decode(&interface.encode().unwrap()).unwrap(),
            interface
        );
        let mut old = interface.clone();
        old.format_version = 9;
        assert!(old
            .validate()
            .unwrap_err()
            .to_string()
            .contains("version 10"));

        let mut invalid_path = interface.clone();
        if let Some(ValueType::BorrowedStringOptionRecord { field_path, .. }) =
            invalid_path.exports[0].signature.result.as_mut()
        {
            *field_path = vec![1];
        }
        assert!(invalid_path
            .validate()
            .unwrap_err()
            .to_string()
            .contains("field path or Option depth"));

        let mut invalid_depth = interface;
        if let Some(ValueType::BorrowedStringOptionRecord { depth, .. }) =
            invalid_depth.exports[0].signature.result.as_mut()
        {
            *depth = 2;
        }
        assert!(invalid_depth.validate().is_err());
    }

    #[test]
    fn borrowed_string_option_rejects_sources_that_are_not_lent_strings() {
        let package = PackageIdentity {
            name: "borrowed_text".into(),
            version: None,
        };
        for source in [
            Parameter {
                access: ParameterAccess::Owned,
                ty: ValueType::String,
            },
            Parameter {
                access: ParameterAccess::Borrow,
                ty: ValueType::I32,
            },
        ] {
            let invalid = PackageInterface::new(
                package.clone(),
                vec![PackageExport {
                    alias: "prefix".into(),
                    target: "api::prefix".into(),
                    signature: FunctionSignature {
                        parameters: vec![source],
                        result: Some(ValueType::BorrowedStringOption {
                            source_parameter: 0,
                        }),
                    },
                }],
            );
            assert!(invalid.is_err());
        }
    }

    #[test]
    fn interface_round_trips_and_is_byte_deterministic() {
        let first = sample().encode().unwrap();
        let second = sample().encode().unwrap();
        assert_eq!(first, second);
        assert_eq!(PackageInterface::decode(&first).unwrap(), sample());
    }

    #[test]
    fn version_two_unit_parameters_round_trip_and_version_one_remains_readable() {
        let mut interface = PackageInterface::new(
            PackageIdentity {
                name: "unit_api".into(),
                version: None,
            },
            vec![PackageExport {
                alias: "ignore".into(),
                target: "api::ignore".into(),
                signature: FunctionSignature {
                    parameters: vec![Parameter {
                        access: ParameterAccess::Owned,
                        ty: ValueType::Unit,
                    }],
                    result: None,
                },
            }],
        )
        .unwrap();
        interface.format_version = 2;
        assert_eq!(interface.format_version, 2);
        let encoded = interface.encode().unwrap();
        assert_eq!(PackageInterface::decode(&encoded).unwrap(), interface);

        let mut legacy = sample();
        legacy.format_version = 1;
        assert_eq!(
            PackageInterface::decode(&legacy.encode().unwrap()).unwrap(),
            legacy
        );

        let mut invalid_legacy = interface;
        invalid_legacy.format_version = 1;
        assert!(invalid_legacy
            .validate()
            .unwrap_err()
            .to_string()
            .contains("version 2"));

        let borrowed_unit = PackageInterface::new(
            PackageIdentity {
                name: "unit_api".into(),
                version: None,
            },
            vec![PackageExport {
                alias: "ignore".into(),
                target: "api::ignore".into(),
                signature: FunctionSignature {
                    parameters: vec![Parameter {
                        access: ParameterAccess::Borrow,
                        ty: ValueType::Unit,
                    }],
                    result: None,
                },
            }],
        )
        .unwrap_err();
        assert!(borrowed_unit.to_string().contains("must be owned"));
    }

    #[test]
    fn string_signatures_require_v3_and_owned_parameters() {
        let mut interface = PackageInterface::new(
            PackageIdentity {
                name: "text_api".into(),
                version: None,
            },
            vec![PackageExport {
                alias: "echo".into(),
                target: "api::echo".into(),
                signature: FunctionSignature {
                    parameters: vec![Parameter {
                        access: ParameterAccess::Owned,
                        ty: ValueType::String,
                    }],
                    result: Some(ValueType::String),
                },
            }],
        )
        .unwrap();
        assert_eq!(interface.format_version, FORMAT_VERSION);
        assert_eq!(
            PackageInterface::decode(&interface.encode().unwrap()).unwrap(),
            interface
        );

        let depth_sixteen =
            (0..15).fold(ValueType::U32, |inner, _| ValueType::List(Box::new(inner)));
        PackageInterface::new(
            interface.package.clone(),
            vec![PackageExport {
                alias: "deep".into(),
                target: "api::deep".into(),
                signature: FunctionSignature {
                    parameters: vec![Parameter {
                        access: ParameterAccess::Owned,
                        ty: ValueType::List(Box::new(depth_sixteen)),
                    }],
                    result: None,
                },
            }],
        )
        .unwrap();

        interface.format_version = 2;
        assert!(interface
            .validate()
            .unwrap_err()
            .to_string()
            .contains("version 3"));

        interface.format_version = 3;
        interface.exports[0].alias = PACKAGE_RESERVE_EXPORT.into();
        assert!(interface
            .validate()
            .unwrap_err()
            .to_string()
            .contains("reserved for package ABI adaptation"));
    }

    #[test]
    fn recursive_list_signatures_require_v4_and_valid_shapes() {
        let interface = PackageInterface::new(
            PackageIdentity {
                name: "collections".into(),
                version: None,
            },
            vec![PackageExport {
                alias: "echo".into(),
                target: "api::echo".into(),
                signature: FunctionSignature {
                    parameters: vec![Parameter {
                        access: ParameterAccess::Owned,
                        ty: ValueType::List(Box::new(ValueType::List(Box::new(ValueType::String)))),
                    }],
                    result: Some(ValueType::List(Box::new(ValueType::U32))),
                },
            }],
        )
        .unwrap();
        assert_eq!(interface.format_version, FORMAT_VERSION);
        assert_eq!(
            PackageInterface::decode(&interface.encode().unwrap()).unwrap(),
            interface
        );

        let mut old = interface.clone();
        old.format_version = 3;
        assert!(old
            .validate()
            .unwrap_err()
            .to_string()
            .contains("List signatures require package interface version 4"));

        let borrowed = PackageInterface::new(
            interface.package.clone(),
            vec![PackageExport {
                alias: "borrowed".into(),
                target: "api::borrowed".into(),
                signature: FunctionSignature {
                    parameters: vec![Parameter {
                        access: ParameterAccess::Borrow,
                        ty: ValueType::List(Box::new(ValueType::U32)),
                    }],
                    result: None,
                },
            }],
        );
        assert_eq!(
            borrowed.unwrap().exports[0].signature.parameters[0].access,
            ParameterAccess::Borrow
        );

        let too_deep = (0..16).fold(ValueType::U32, |inner, _| ValueType::List(Box::new(inner)));
        let invalid = PackageInterface::new(
            interface.package.clone(),
            vec![PackageExport {
                alias: "too_deep".into(),
                target: "api::too_deep".into(),
                signature: FunctionSignature {
                    parameters: vec![Parameter {
                        access: ParameterAccess::Owned,
                        ty: ValueType::List(Box::new(too_deep)),
                    }],
                    result: None,
                },
            }],
        );
        assert!(invalid
            .unwrap_err()
            .to_string()
            .contains("excessively nested"));

        let unit_list = PackageInterface::new(
            interface.package,
            vec![PackageExport {
                alias: "unit_list".into(),
                target: "api::unit_list".into(),
                signature: FunctionSignature {
                    parameters: vec![Parameter {
                        access: ParameterAccess::Owned,
                        ty: ValueType::List(Box::new(ValueType::Unit)),
                    }],
                    result: None,
                },
            }],
        );
        assert!(unit_list.is_err());
    }

    #[test]
    fn record_interfaces_validate_canonical_layouts_and_type_references() {
        let point = PackageType {
            module: "geometry".into(),
            name: "Point".into(),
            size: 8,
            align: 4,
            fields: vec![
                RecordField {
                    name: "x".into(),
                    public: true,
                    offset: 0,
                    ty: ValueType::I32,
                },
                RecordField {
                    name: "y".into(),
                    public: false,
                    offset: 4,
                    ty: ValueType::I16,
                },
            ],
        };
        let interface = PackageInterface::new_with_types(
            PackageIdentity {
                name: "geometry".into(),
                version: None,
            },
            vec![PackageExport {
                alias: "translate".into(),
                target: "geometry::translate".into(),
                signature: FunctionSignature {
                    parameters: vec![Parameter {
                        access: ParameterAccess::Owned,
                        ty: ValueType::Record {
                            module: "geometry".into(),
                            name: "Point".into(),
                        },
                    }],
                    result: Some(ValueType::List(Box::new(ValueType::Record {
                        module: "geometry".into(),
                        name: "Point".into(),
                    }))),
                },
            }],
            vec![point.clone()],
            vec![PackageTypeExport {
                alias: "Point".into(),
                target: "geometry::Point".into(),
            }],
        )
        .unwrap();
        assert_eq!(interface.format_version, FORMAT_VERSION);
        assert_eq!(
            PackageInterface::decode(&interface.encode().unwrap()).unwrap(),
            interface
        );

        let mut bad_offset = point.clone();
        bad_offset.fields[1].offset = 5;
        assert!(PackageInterface::new_with_types(
            interface.package.clone(),
            interface.exports.clone(),
            vec![bad_offset],
            interface.type_exports.clone(),
        )
        .unwrap_err()
        .to_string()
        .contains("noncanonical offset"));

        let mut by_value_recursive = point;
        by_value_recursive.fields[0].ty = ValueType::Record {
            module: "geometry".into(),
            name: "Point".into(),
        };
        assert!(PackageInterface::new_with_types(
            interface.package,
            Vec::new(),
            vec![by_value_recursive],
            Vec::new(),
        )
        .is_err());
    }

    #[test]
    fn fixed_array_signatures_require_v7_and_copy_canonical_inline_values() {
        let array = ValueType::Array {
            element: Box::new(ValueType::I32),
            length: 3,
        };
        let interface = PackageInterface::new(
            PackageIdentity {
                name: "arrays".into(),
                version: None,
            },
            vec![PackageExport {
                alias: "roundtrip".into(),
                target: "api::roundtrip".into(),
                signature: FunctionSignature {
                    parameters: vec![Parameter {
                        access: ParameterAccess::Owned,
                        ty: array.clone(),
                    }],
                    result: Some(array.clone()),
                },
            }],
        )
        .unwrap();
        assert_eq!(interface.format_version, FORMAT_VERSION);
        assert_eq!(value_storage_size(&array, &[], &[]).unwrap(), 12);
        let mut legacy = interface.clone();
        legacy.format_version = 6;
        assert!(legacy
            .validate()
            .unwrap_err()
            .to_string()
            .contains("version 7"));
        assert!(PackageInterface::new(
            interface.package.clone(),
            vec![PackageExport {
                alias: "empty".into(),
                target: "api::empty".into(),
                signature: FunctionSignature {
                    parameters: vec![Parameter {
                        access: ParameterAccess::Owned,
                        ty: ValueType::Array {
                            element: Box::new(ValueType::I32),
                            length: 0,
                        },
                    }],
                    result: None,
                },
            }],
        )
        .is_err());

        let mut guest = Guest([vec![0; 256], vec![0; 256]]);
        guest.0[0][32..44].copy_from_slice(
            &[7i32, -2, 42]
                .into_iter()
                .flat_map(i32::to_le_bytes)
                .collect::<Vec<_>>(),
        );
        copy_owned_value_with_aggregates(&mut guest, 0, 32, 1, (), (), 96, &array, &[], &[])
            .unwrap();
        assert_eq!(&guest.0[1][96..108], &guest.0[0][32..44]);
        release_owned_value_with_aggregates(&mut guest, 1, 96, (), &array, &[], &[]).unwrap();
        assert_eq!(&guest.0[1][96..108], &[0; 12]);
    }

    #[test]
    fn record_copy_and_cleanup_transfer_nested_string_ownership() {
        let record = PackageType {
            module: "api".into(),
            name: "Label".into(),
            size: 16,
            align: 4,
            fields: vec![
                RecordField {
                    name: "id".into(),
                    public: true,
                    offset: 0,
                    ty: ValueType::I32,
                },
                RecordField {
                    name: "text".into(),
                    public: true,
                    offset: 4,
                    ty: ValueType::String,
                },
            ],
        };
        let ty = ValueType::Record {
            module: "api".into(),
            name: "Label".into(),
        };
        let mut guest = Guest([vec![0; 1024], vec![0; 1024]]);
        guest.0[0][64..68].copy_from_slice(&42i32.to_le_bytes());
        guest.0[0][68..72].copy_from_slice(&24u32.to_le_bytes());
        guest.0[0][72..76].copy_from_slice(&3u32.to_le_bytes());
        guest.0[0][76..80].copy_from_slice(&16u32.to_le_bytes());
        guest.0[0][16..20].copy_from_slice(&3u32.to_le_bytes());
        guest.0[0][24..27].copy_from_slice(b"abc");

        copy_owned_value_with_types(
            &mut guest,
            0,
            64,
            1,
            (),
            (),
            128,
            &ty,
            std::slice::from_ref(&record),
        )
        .unwrap();
        assert_eq!(&guest.0[1][128..132], &42i32.to_le_bytes());
        let descriptor = &guest.0[1][132..144];
        let address = u32::from_le_bytes(descriptor[0..4].try_into().unwrap()) as usize;
        let allocation = u32::from_le_bytes(descriptor[8..12].try_into().unwrap()) as usize;
        assert_eq!(&guest.0[1][address..address + 3], b"abc");
        assert_ne!(allocation, 0);

        release_owned_value_with_types(&mut guest, 0, 64, (), &ty, std::slice::from_ref(&record))
            .unwrap();
        assert_eq!(&guest.0[0][64..80], &[0; 16]);
        release_owned_value_with_types(&mut guest, 1, 128, (), &ty, std::slice::from_ref(&record))
            .unwrap();
        assert_eq!(&guest.0[1][128..144], &[0; 16]);
    }

    #[test]
    fn enum_interfaces_validate_variant_layouts_and_owned_string_payloads() {
        let enumeration = PackageEnum {
            module: "api".into(),
            name: "Message".into(),
            size: 16,
            align: 4,
            tag_size: 1,
            variants: vec![
                PackageEnumVariant {
                    name: "Empty".into(),
                    fields: Vec::new(),
                },
                PackageEnumVariant {
                    name: "Text".into(),
                    fields: vec![EnumField {
                        offset: 4,
                        ty: ValueType::String,
                    }],
                },
            ],
        };
        let ty = ValueType::Enum {
            module: "api".into(),
            name: "Message".into(),
        };
        let interface = PackageInterface::new_with_aggregates(
            PackageIdentity {
                name: "messages".into(),
                version: None,
            },
            vec![PackageExport {
                alias: "echo".into(),
                target: "api::echo".into(),
                signature: FunctionSignature {
                    parameters: vec![Parameter {
                        access: ParameterAccess::Owned,
                        ty: ty.clone(),
                    }],
                    result: Some(ty),
                },
            }],
            Vec::new(),
            vec![enumeration.clone()],
            vec![PackageTypeExport {
                alias: "Message".into(),
                target: "api::Message".into(),
            }],
        )
        .unwrap();
        assert_eq!(interface.format_version, FORMAT_VERSION);
        assert_eq!(
            PackageInterface::decode(&interface.encode().unwrap()).unwrap(),
            interface
        );

        let mut old = interface.clone();
        old.format_version = 5;
        assert!(old
            .validate()
            .unwrap_err()
            .to_string()
            .contains("enum signatures require package interface version 6"));

        let mut bad_layout = enumeration;
        bad_layout.variants[1].fields[0].offset = 1;
        assert!(PackageInterface::new_with_aggregates(
            interface.package.clone(),
            interface.exports,
            Vec::new(),
            vec![bad_layout],
            interface.type_exports,
        )
        .unwrap_err()
        .to_string()
        .contains("noncanonical payload offset"));
    }

    #[test]
    fn enum_copy_and_cleanup_touch_only_the_active_variant_payload() {
        let enumeration = PackageEnum {
            module: "api".into(),
            name: "Message".into(),
            size: 16,
            align: 4,
            tag_size: 1,
            variants: vec![
                PackageEnumVariant {
                    name: "Empty".into(),
                    fields: Vec::new(),
                },
                PackageEnumVariant {
                    name: "Text".into(),
                    fields: vec![EnumField {
                        offset: 4,
                        ty: ValueType::String,
                    }],
                },
            ],
        };
        let ty = ValueType::Enum {
            module: "api".into(),
            name: "Message".into(),
        };
        let mut guest = Guest([vec![0; 1024], vec![0; 1024]]);
        guest.0[0][64] = 1;
        guest.0[0][68..72].copy_from_slice(&24u32.to_le_bytes());
        guest.0[0][72..76].copy_from_slice(&3u32.to_le_bytes());
        guest.0[0][76..80].copy_from_slice(&16u32.to_le_bytes());
        guest.0[0][16..20].copy_from_slice(&3u32.to_le_bytes());
        guest.0[0][24..27].copy_from_slice(b"hey");
        let enums = std::slice::from_ref(&enumeration);

        copy_owned_value_with_aggregates(&mut guest, 0, 64, 1, (), (), 128, &ty, &[], enums)
            .unwrap();
        assert_eq!(guest.0[1][128], 1);
        let copied_address = u32::from_le_bytes(guest.0[1][132..136].try_into().unwrap());
        assert_eq!(
            &guest.0[1][copied_address as usize..copied_address as usize + 3],
            b"hey"
        );

        release_owned_value_with_aggregates(&mut guest, 0, 64, (), &ty, &[], enums).unwrap();
        release_owned_value_with_aggregates(&mut guest, 1, 128, (), &ty, &[], enums).unwrap();
        assert_eq!(&guest.0[0][64..80], &[0; 16]);
        assert_eq!(&guest.0[1][128..144], &[0; 16]);
    }

    #[test]
    fn string_signature_requires_validated_private_memory_hooks() {
        use wasm_encoder::{
            CodeSection, ExportKind, ExportSection, Function, FunctionSection, Module, TypeSection,
            ValType,
        };

        let interface = PackageInterface::new(
            PackageIdentity {
                name: "text_api".into(),
                version: None,
            },
            vec![PackageExport {
                alias: "echo".into(),
                target: "api::echo".into(),
                signature: FunctionSignature {
                    parameters: vec![Parameter {
                        access: ParameterAccess::Owned,
                        ty: ValueType::String,
                    }],
                    result: Some(ValueType::String),
                },
            }],
        )
        .unwrap();
        let mut module = Module::new();
        let mut types = TypeSection::new();
        types.ty().function([ValType::I32, ValType::I32], []);
        module.section(&types);
        let mut functions = FunctionSection::new();
        functions.function(0);
        module.section(&functions);
        let mut exports = ExportSection::new();
        exports.export("echo", ExportKind::Func, 0);
        module.section(&exports);
        let mut body = Function::new([]);
        body.instruction(&wasm_encoder::Instruction::End);
        let mut code = CodeSection::new();
        code.function(&body);
        module.section(&code);

        let wasm = interface.append_to_wasm(&module.finish()).unwrap();
        assert!(interface
            .validate_wasm(&wasm)
            .unwrap_err()
            .to_string()
            .contains(PACKAGE_MEMORY_EXPORT));

        let borrowed = PackageInterface::new(
            PackageIdentity {
                name: "scalar_reference".into(),
                version: None,
            },
            vec![PackageExport {
                alias: "next".into(),
                target: "api::next".into(),
                signature: FunctionSignature {
                    parameters: vec![Parameter {
                        access: ParameterAccess::Borrow,
                        ty: ValueType::I64,
                    }],
                    result: Some(ValueType::I64),
                },
            }],
        )
        .unwrap();
        let mut module = Module::new();
        let mut types = TypeSection::new();
        types.ty().function([ValType::I32], [ValType::I64]);
        module.section(&types);
        let mut functions = FunctionSection::new();
        functions.function(0);
        module.section(&functions);
        let mut exports = ExportSection::new();
        exports.export("next", ExportKind::Func, 0);
        module.section(&exports);
        let mut body = Function::new([]);
        body.instruction(&wasm_encoder::Instruction::I64Const(1));
        body.instruction(&wasm_encoder::Instruction::End);
        let mut code = CodeSection::new();
        code.function(&body);
        module.section(&code);
        let wasm = borrowed.append_to_wasm(&module.finish()).unwrap();
        assert!(borrowed
            .validate_wasm(&wasm)
            .unwrap_err()
            .to_string()
            .contains(PACKAGE_MEMORY_EXPORT));
    }

    #[test]
    fn wasm_section_round_trips_and_rejects_missing_or_duplicate_sections() {
        let wasm = b"\0asm\x01\0\0\0";
        let attached = sample().append_to_wasm(wasm).unwrap();
        assert_eq!(PackageInterface::from_wasm(&attached).unwrap(), sample());
        assert_eq!(
            PackageInterface::from_wasm(wasm),
            Err(Error::MissingSection)
        );
        let duplicate = append_custom_section(&attached, SECTION, &sample().encode().unwrap());
        assert_eq!(
            PackageInterface::from_wasm(&duplicate),
            Err(Error::DuplicateSection)
        );
    }

    #[test]
    fn duplicate_aliases_and_unsorted_metadata_are_rejected() {
        let mut duplicate = sample();
        duplicate.exports.push(duplicate.exports[0].clone());
        assert!(duplicate.validate().is_err());
        let mut unsorted = sample();
        unsorted.exports.push(PackageExport {
            alias: "a".into(),
            target: "ops::a".into(),
            signature: FunctionSignature {
                parameters: Vec::new(),
                result: None,
            },
        });
        let bytes = serde_json::to_vec(&unsorted).unwrap();
        assert!(PackageInterface::decode(&bytes).is_err());
    }

    #[test]
    fn invalid_manifest_paths_and_export_aliases_are_rejected() {
        let mut invalid_alias = sample();
        invalid_alias.exports[0].alias = "add now".into();
        assert!(invalid_alias.validate().is_err());

        let mut invalid_target = sample();
        invalid_target.exports[0].target = "ops::../add".into();
        assert!(invalid_target.validate().is_err());
    }

    #[test]
    fn bundled_dependencies_round_trip_and_reject_duplicate_modules() {
        use wasm_encoder::{
            CodeSection, ExportKind, ExportSection, Function, FunctionSection, Instruction, Module,
            TypeSection,
        };

        let interface = PackageInterface::new(
            PackageIdentity {
                name: "codec".into(),
                version: Some("1".into()),
            },
            vec![PackageExport {
                alias: "identity".into(),
                target: "api::identity".into(),
                signature: FunctionSignature {
                    parameters: Vec::new(),
                    result: None,
                },
            }],
        )
        .unwrap();
        let mut dependency = Module::new();
        let mut types = TypeSection::new();
        types.ty().function([], []);
        let mut functions = FunctionSection::new();
        functions.function(0);
        let mut exports = ExportSection::new();
        exports.export("identity", ExportKind::Func, 0);
        let mut function = Function::new([]);
        function.instruction(&Instruction::End);
        let mut code = CodeSection::new();
        code.function(&function);
        dependency
            .section(&types)
            .section(&functions)
            .section(&exports)
            .section(&code);
        let dependency = interface.append_to_wasm(&dependency.finish()).unwrap();
        let root = b"\0asm\x01\0\0\0";
        let bundled = append_bundled_dependency(
            root,
            "memobits:package:codec@1",
            &["identity".into()],
            &dependency,
        )
        .unwrap();
        assert_eq!(
            bundled_dependencies(&bundled).unwrap(),
            [BundledDependency {
                module: "memobits:package:codec@1".into(),
                exports: vec!["identity".into()],
                wasm: dependency.clone(),
            }]
        );
        let duplicated = append_custom_section(
            &bundled,
            BUNDLED_DEPENDENCY_SECTION,
            custom_sections(&bundled, BUNDLED_DEPENDENCY_SECTION).unwrap()[0],
        );
        assert!(bundled_dependencies(&duplicated).is_err());
    }
}
