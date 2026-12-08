use crate::codec::definition_path;
use crate::model::{Error, PackageEnum, PackageInterface, PackageType, ValueType};
use std::collections::BTreeSet;

pub(crate) fn align_up(value: u32, align: u32) -> Option<u32> {
    value
        .checked_add(align - 1)
        .map(|value| value & !(align - 1))
}

pub(crate) fn split_record_path(path: &str) -> (&str, &str) {
    path.rsplit_once("::").unwrap_or(("", path))
}

pub(crate) fn value_references_exist(ty: &ValueType, type_ids: &BTreeSet<(&str, &str)>) -> bool {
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

pub(crate) fn module_path(value: &str) -> bool {
    value.is_empty() || definition_path(value)
}

pub(crate) fn contains_borrowed_option_field(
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

pub(crate) fn storage_layout_for(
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

pub(crate) fn validate_aggregate_cycles(interface: &PackageInterface) -> Result<(), Error> {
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

pub(crate) fn element_stride(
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

pub(crate) fn package_record<'a>(
    types: &'a [PackageType],
    module: &str,
    name: &str,
) -> Result<&'a PackageType, String> {
    types
        .iter()
        .find(|record| record.module == module && record.name == name)
        .ok_or_else(|| format!("package record layout '{module}::{name}' is missing"))
}

pub(crate) fn borrowed_record_field<'a>(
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

pub(crate) fn borrowed_record_field_location<'a>(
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

pub(crate) fn borrowed_record_option_paths(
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

pub(crate) fn package_enum<'a>(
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

pub(crate) fn value_storage_layout(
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
