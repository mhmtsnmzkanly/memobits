use crate::layout::{
    align_up, borrowed_record_field, borrowed_record_option_paths, contains_borrowed_option_field,
    module_path, split_record_path, storage_layout_for, validate_aggregate_cycles,
    value_references_exist,
};
use crate::model::{
    BundledDependency, Error, PackageEnum, PackageExport, PackageIdentity, PackageInterface,
    PackageType, PackageTypeExport, ParameterAccess, ValueType, BUNDLED_DEPENDENCY_SECTION,
    BUNDLE_FORMAT_VERSION, FORMAT_VERSION, OLDEST_FORMAT_VERSION, PACKAGE_MEMORY_EXPORT,
    PACKAGE_RELEASE_EXPORT, PACKAGE_RESERVE_EXPORT, SECTION,
};
use std::collections::BTreeSet;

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
    let interface = linked_interface(module, dependency)?;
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
        let interface = linked_interface(&module, dependency_wasm)?;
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

fn linked_interface(module: &str, wasm: &[u8]) -> Result<PackageInterface, Error> {
    let interface = PackageInterface::from_wasm(wasm)?;
    interface.validate_wasm(wasm)?;
    if module != package_module_name(&interface.package) {
        return Err(Error::Invalid(format!(
            "bundled module name '{module}' does not match package identity"
        )));
    }
    if let Some(header) = crate::artifact::Header::read(wasm)? {
        if header.kind != crate::artifact::Kind::Library || header.package != interface.package {
            return Err(Error::Invalid(format!(
                "dependency header identity mismatch for '{module}'"
            )));
        }
    }
    Ok(interface)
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

pub(crate) fn definition_path(value: &str) -> bool {
    !value.is_empty() && value.split("::").all(identifier)
}

pub(crate) fn custom_sections<'a>(wasm: &'a [u8], wanted: &str) -> Result<Vec<&'a [u8]>, Error> {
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

pub(crate) fn append_custom_section(wasm: &[u8], name: &str, payload: &[u8]) -> Vec<u8> {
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
