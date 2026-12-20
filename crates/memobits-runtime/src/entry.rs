use memobits_entry_abi::{Family, Metadata, Scalar, ERROR_ID_BYTES, RESULT_ALIGNMENT};
use std::fmt;

use crate::{RunError, RunValue};

/// A scalar success payload or a String field decoded using its source type.
#[derive(Clone, Debug, PartialEq)]
pub enum EntrySuccess {
    Unit,
    Bool(bool),
    Char(char),
    I8(i8),
    I16(i16),
    I32(i32),
    I64(i64),
    U8(u8),
    U16(u16),
    U32(u32),
    U64(u64),
    F32(f32),
    F64(f64),
    String(String),
    Enum(String),
    Variant(String, Option<Box<EntrySuccess>>),
    List(Vec<EntrySuccess>),
    Tuple(Vec<EntrySuccess>),
    Record(Vec<(String, EntrySuccess)>),
}

impl fmt::Display for EntrySuccess {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Unit => f.write_str("unit"),
            Self::Bool(value) => write!(f, "bool({value})"),
            Self::Char(value) => write!(f, "char({value:?})"),
            Self::I8(value) => write!(f, "i8({value})"),
            Self::I16(value) => write!(f, "i16({value})"),
            Self::I32(value) => write!(f, "i32({value})"),
            Self::I64(value) => write!(f, "i64({value})"),
            Self::U8(value) => write!(f, "u8({value})"),
            Self::U16(value) => write!(f, "u16({value})"),
            Self::U32(value) => write!(f, "u32({value})"),
            Self::U64(value) => write!(f, "u64({value})"),
            Self::F32(value) => write!(f, "f32({value:?})"),
            Self::F64(value) => write!(f, "f64({value:?})"),
            Self::String(value) => write!(f, "string({value:?})"),
            Self::Enum(value) => write!(f, "enum({value})"),
            Self::Variant(name, payload) => match payload {
                Some(payload) => write!(f, "variant({name}, {payload})"),
                None => write!(f, "variant({name})"),
            },
            Self::Record(fields) => {
                f.write_str("record(")?;
                for (index, (name, value)) in fields.iter().enumerate() {
                    if index != 0 {
                        f.write_str(", ")?;
                    }
                    write!(f, "{name}={value}")?;
                }
                f.write_str(")")
            }
            Self::Tuple(values) | Self::List(values) => {
                f.write_str(if matches!(self, Self::Tuple(_)) {
                    "tuple(["
                } else {
                    "list(["
                })?;
                for (index, value) in values.iter().enumerate() {
                    if index != 0 {
                        f.write_str(", ")?;
                    }
                    write!(f, "{value}")?;
                }
                f.write_str("])")
            }
        }
    }
}

/// The host-visible part of a returned error.
#[derive(Clone, Debug, PartialEq)]
pub struct ReturnedError {
    pub type_name: String,
    pub code: u32,
    pub fields: Vec<ReturnedErrorField>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct ReturnedErrorField {
    pub name: String,
    pub value: EntrySuccess,
}

/// A normal return from a compiler-known outcome entry: `T ! E` returns `Ok`
/// or `Err`; `T ?! E` (`Result<Option<T>, E>`) returns `OkSome`, `OkNone` or `Err`.
#[derive(Clone, Debug, PartialEq)]
pub enum EntryOutcome {
    Ok(EntrySuccess),
    OkSome(EntrySuccess),
    OkNone,
    Err(ReturnedError),
}

impl fmt::Display for EntryOutcome {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Ok(value) => write!(f, "Ok({value})"),
            Self::OkSome(value) => write!(f, "Ok(Some({value}))"),
            Self::OkNone => f.write_str("Ok(None)"),
            Self::Err(error) => {
                write!(f, "Err({}, code={}", error.type_name, error.code)?;
                for field in &error.fields {
                    write!(f, ", {}={}", field.name, field.value)?;
                }
                f.write_str(")")
            }
        }
    }
}

pub(crate) fn decode(
    metadata: Metadata<'_>,
    memory: &[u8],
    address: u32,
    size: u32,
) -> Result<RunValue, RunError> {
    if size != metadata.size {
        return Err(invalid("returned size differs from entry metadata"));
    }
    if address < RESULT_ALIGNMENT || !address.is_multiple_of(RESULT_ALIGNMENT) {
        return Err(invalid("unaligned or reserved entry result address"));
    }
    let result = address
        .checked_add(size)
        .and_then(|end| memory.get(address as usize..end as usize))
        .ok_or_else(|| invalid("entry result is outside guest memory"))?;
    let payload = &result[usize::from(metadata.payload_offset)..];
    match (metadata.family, result[0]) {
        (Family::OwnedString, _) => decode_string(memory, result).map(RunValue::String),
        (Family::Option, 0) => Ok(RunValue::Option(Some(read_success(
            metadata.success,
            payload,
        )?))),
        (Family::Option, 1) => Ok(RunValue::Option(None)),
        (Family::Option, _) => Err(invalid("unknown optional tag")),
        (Family::NestedOption, 0..=1) => {
            let width = metadata.success.width() as usize;
            let depth =
                (usize::from(metadata.payload_offset) + usize::from(metadata.inner_offset)) / width;
            for level in 0..depth {
                let tag = result[level * width];
                if tag > 1 {
                    return Err(invalid("unknown nested optional tag"));
                }
                if tag == 1 {
                    return Ok(if depth == 2 {
                        if level == 0 {
                            RunValue::NestedOption(None)
                        } else {
                            RunValue::NestedOption(Some(None))
                        }
                    } else {
                        RunValue::DeepOption {
                            some_depth: level as u8,
                            value: None,
                        }
                    });
                }
            }
            let value = read_success(metadata.success, &result[depth * width..])?;
            Ok(if depth == 2 {
                RunValue::NestedOption(Some(Some(value)))
            } else {
                RunValue::DeepOption {
                    some_depth: depth as u8,
                    value: Some(value),
                }
            })
        }
        (Family::NestedOption, _) => Err(invalid("unknown optional tag")),
        (Family::Result, 0) => Ok(RunValue::Outcome(EntryOutcome::Ok(read_success(
            metadata.success,
            payload,
        )?))),
        (Family::OptionalResult, 0) => match payload[0] {
            0 => Ok(RunValue::Outcome(EntryOutcome::OkSome(read_success(
                metadata.success,
                &payload[usize::from(metadata.inner_offset)..],
            )?))),
            1 => Ok(RunValue::Outcome(EntryOutcome::OkNone)),
            _ => Err(invalid("unknown optional tag")),
        },
        (_, 1) => {
            let (identity, code) = payload.split_at(ERROR_ID_BYTES as usize);
            let identity = u32::from_le_bytes(identity.try_into().expect("four identity bytes"));
            if identity != metadata.error_id {
                return Err(invalid("unrecognized concrete error identity"));
            }
            let descriptions = memobits_entry_abi::parse_error_fields(metadata.error_fields)
                .ok_or_else(|| invalid("invalid Error field metadata"))?;
            let (code, fields) = if descriptions.is_empty() {
                (
                    u32::from_le_bytes(code[..4].try_into().expect("validated payload size")),
                    Vec::new(),
                )
            } else {
                let mut code_value = None;
                let mut fields = Vec::with_capacity(descriptions.len().saturating_sub(1));
                for field in descriptions {
                    let start = field.source_offset as usize;
                    let end = start
                        .checked_add(field.source_width() as usize)
                        .ok_or_else(|| invalid("Error field range overflow"))?;
                    let field_bytes = payload
                        .get(start..end)
                        .ok_or_else(|| invalid("Error field lies outside the result"))?;
                    let value = if field.scalar == Scalar::String {
                        EntrySuccess::String(read_error_string(memory, field_bytes)?)
                    } else if field.scalar.is_unit_enum() {
                        let tag = match field.scalar.width() {
                            1 => field_bytes[0] as usize,
                            2 => u16::from_le_bytes(field_bytes.try_into().expect("enum tag"))
                                as usize,
                            4 => u32::from_le_bytes(field_bytes.try_into().expect("enum tag"))
                                as usize,
                            _ => unreachable!("enum discriminants are 1, 2, or 4 bytes"),
                        };
                        let cases = field
                            .enum_cases
                            .expect("validated enum cases")
                            .split('|')
                            .collect::<Vec<_>>();
                        EntrySuccess::Enum(
                            cases
                                .get(tag)
                                .ok_or_else(|| invalid("Error enum tag is out of range"))?
                                .to_string(),
                        )
                    } else if field.scalar.is_payload_enum() {
                        let tag = match field.scalar.width() {
                            1 => field_bytes[0] as usize,
                            2 => u16::from_le_bytes(
                                field_bytes[..2].try_into().expect("variant tag"),
                            ) as usize,
                            4 => u32::from_le_bytes(
                                field_bytes[..4].try_into().expect("variant tag"),
                            ) as usize,
                            _ => unreachable!("variant discriminants are 1, 2, or 4 bytes"),
                        };
                        let cases = field
                            .enum_cases
                            .expect("validated variant cases")
                            .split('|')
                            .collect::<Vec<_>>();
                        let case = cases
                            .get(tag)
                            .ok_or_else(|| invalid("Error variant tag is out of range"))?;
                        let (name, payload_scalar) = match case.split_once(':') {
                            Some((name, scalar)) => (
                                name,
                                Some(
                                    Scalar::from_tag(scalar.parse().unwrap())
                                        .expect("validated scalar"),
                                ),
                            ),
                            None => (*case, None),
                        };
                        let payload = payload_scalar
                            .map(|scalar| {
                                let layout = field
                                    .scalar
                                    .variant_layout(
                                        field.enum_cases.expect("validated variant cases"),
                                    )
                                    .expect("validated variant layout");
                                let offset = layout.payload_offset as usize;
                                read_success(
                                    scalar,
                                    &field_bytes[offset..offset + scalar.width() as usize],
                                )
                                .map(Box::new)
                            })
                            .transpose()?;
                        EntrySuccess::Variant(name.to_owned(), payload)
                    } else if field.scalar.list_element().is_some() {
                        read_error_list(memory, field_bytes, field.scalar)?
                    } else {
                        read_success(field.scalar, field_bytes)?
                    };
                    if field.name == "code" {
                        let EntrySuccess::U32(value) = value else {
                            return Err(invalid("invalid Error code field metadata"));
                        };
                        code_value = Some(value);
                    } else {
                        fields.push(ReturnedErrorField {
                            name: field.name.to_owned(),
                            value,
                        });
                    }
                }
                (
                    code_value.ok_or_else(|| invalid("missing Error code field metadata"))?,
                    fields,
                )
            };
            Ok(RunValue::Outcome(EntryOutcome::Err(ReturnedError {
                type_name: metadata.error_name.to_owned(),
                code,
                fields,
            })))
        }
        _ => Err(invalid("unknown entry outcome tag")),
    }
}

fn read_success(kind: Scalar, payload: &[u8]) -> Result<EntrySuccess, RunError> {
    if kind == Scalar::Unit {
        return Ok(EntrySuccess::Unit);
    }
    let payload = &payload[..kind.width() as usize];
    Ok(match kind {
        Scalar::Bool => EntrySuccess::Bool(match payload[0] {
            0 => false,
            1 => true,
            _ => return Err(invalid("invalid bool success payload")),
        }),
        Scalar::Char => EntrySuccess::Char(
            char::from_u32(u32::from_le_bytes(payload.try_into().unwrap()))
                .ok_or_else(|| invalid("invalid char success payload"))?,
        ),
        Scalar::Unit => unreachable!("handled before reading a payload"),
        Scalar::I8 => EntrySuccess::I8(payload[0] as i8),
        Scalar::U8 => EntrySuccess::U8(payload[0]),
        Scalar::I16 => EntrySuccess::I16(i16::from_le_bytes(payload.try_into().unwrap())),
        Scalar::U16 => EntrySuccess::U16(u16::from_le_bytes(payload.try_into().unwrap())),
        Scalar::I32 => EntrySuccess::I32(i32::from_le_bytes(payload.try_into().unwrap())),
        Scalar::U32 => EntrySuccess::U32(u32::from_le_bytes(payload.try_into().unwrap())),
        Scalar::F32 => EntrySuccess::F32(f32::from_le_bytes(payload.try_into().unwrap())),
        Scalar::I64 => EntrySuccess::I64(i64::from_le_bytes(payload.try_into().unwrap())),
        Scalar::U64 => EntrySuccess::U64(u64::from_le_bytes(payload.try_into().unwrap())),
        Scalar::F64 => EntrySuccess::F64(f64::from_le_bytes(payload.try_into().unwrap())),
        Scalar::String => unreachable!("String is only valid in a declared Error field"),
        Scalar::Enum8 | Scalar::Enum16 | Scalar::Enum32 => {
            unreachable!("unit enums are decoded with their case metadata")
        }
        _ => unreachable!("List is only valid in a declared Error field"),
    })
}

fn read_error_list(
    memory: &[u8],
    descriptor: &[u8],
    list: Scalar,
) -> Result<EntrySuccess, RunError> {
    let element = list
        .list_element()
        .ok_or_else(|| invalid("Error List metadata has no element type"))?;
    let pointer = u32::from_le_bytes(descriptor[..4].try_into().unwrap());
    let length = u32::from_le_bytes(descriptor[4..8].try_into().unwrap());
    let allocation = u32::from_le_bytes(descriptor[8..12].try_into().unwrap());
    if length != 0 && (pointer == 0 || allocation == 0) {
        return Err(invalid("Error List has an invalid allocation"));
    }
    let byte_length = length
        .checked_mul(element.width())
        .ok_or_else(|| invalid("Error List range overflow"))?;
    let end = pointer
        .checked_add(byte_length)
        .ok_or_else(|| invalid("Error List range overflow"))?;
    let bytes = memory
        .get(pointer as usize..end as usize)
        .ok_or_else(|| invalid("Error List lies outside guest memory"))?;
    let width = element.width() as usize;
    let values = if element.list_depth() > 0 {
        bytes
            .chunks_exact(width)
            .map(|item| read_error_list(memory, item, element))
            .collect::<Result<Vec<_>, _>>()?
    } else if element == Scalar::String {
        bytes
            .chunks_exact(width)
            .map(|item| read_error_string(memory, item).map(EntrySuccess::String))
            .collect::<Result<Vec<_>, _>>()?
    } else {
        bytes
            .chunks_exact(width)
            .map(|item| read_success(element, item))
            .collect::<Result<Vec<_>, _>>()?
    };
    Ok(EntrySuccess::List(values))
}

// The runner owns a fresh instance per invocation. Copy before dropping its store.
fn decode_string(memory: &[u8], descriptor: &[u8]) -> Result<String, RunError> {
    let word = |bytes: &[u8]| u32::from_le_bytes(bytes.try_into().unwrap());
    let pointer = word(&descriptor[..4]);
    let length = word(&descriptor[4..8]);
    let allocation = word(&descriptor[8..12]);
    if allocation != 0 {
        if !allocation.is_multiple_of(4) || allocation.checked_add(8) != Some(pointer) {
            return Err(invalid("invalid String allocation address"));
        }
        let capacity = memory
            .get(allocation as usize..pointer as usize)
            .map(|header| word(&header[..4]))
            .ok_or_else(|| invalid("missing String allocation header"))?;
        if length > capacity
            || pointer
                .checked_add(capacity)
                .is_none_or(|end| end as usize > memory.len())
        {
            return Err(invalid("invalid String allocation capacity"));
        }
    }
    let end = pointer
        .checked_add(length)
        .ok_or_else(|| invalid("String range overflow"))?;
    if pointer == 0 && length != 0 {
        return Err(invalid("invalid String pointer"));
    }
    let bytes = memory
        .get(pointer as usize..end as usize)
        .ok_or_else(|| invalid("String outside guest memory"))?;
    let value = std::str::from_utf8(bytes).map_err(|_| invalid("invalid String UTF-8"))?;
    let mut result = String::new();
    result
        .try_reserve_exact(value.len())
        .map_err(|_| invalid("String result allocation failed"))?;
    result.push_str(value);
    Ok(result)
}

fn read_error_string(memory: &[u8], descriptor: &[u8]) -> Result<String, RunError> {
    let pointer = u32::from_le_bytes(descriptor[..4].try_into().unwrap());
    let length = u32::from_le_bytes(descriptor[4..8].try_into().unwrap());
    if length != 0 && pointer == 0 {
        return Err(invalid("Error String has an invalid pointer"));
    }
    let end = pointer
        .checked_add(length)
        .ok_or_else(|| invalid("Error String range overflow"))?;
    let bytes = memory
        .get(pointer as usize..end as usize)
        .ok_or_else(|| invalid("Error String lies outside guest memory"))?;
    Ok(std::str::from_utf8(bytes)
        .map_err(|_| invalid("Error String is not valid UTF-8"))?
        .to_owned())
}

pub(crate) fn invalid(message: &str) -> RunError {
    RunError::EntryAbi(message.into())
}

pub(crate) fn application_metadata<'a>(
    module: &'a [u8],
    export: &str,
) -> Result<Option<Application<'a>>, RunError> {
    if export != memobits_entry_abi::ENTRY_EXPORT {
        return Ok(None);
    }
    let mut sections = crate::traps::custom_sections(module, memobits_entry_abi::SECTION);
    let Some(bytes) = sections.next() else {
        return Ok(None);
    };
    let metadata = Metadata::decode(bytes)
        .map(Application::Simple)
        .or_else(|| {
            memobits_entry_abi::aggregate::Layout::decode(bytes).map(Application::Aggregate)
        })
        .ok_or_else(|| invalid("invalid or unsupported entry metadata"))?;
    if sections.next().is_some() {
        return Err(invalid("duplicate entry metadata"));
    }
    Ok(Some(metadata))
}

/// Find outcome metadata for an exact library export alias. The returned
/// fields borrow the custom section bytes, which remain alive for the run.
pub(crate) fn library_metadata<'a>(
    module: &'a [u8],
    alias: &str,
) -> Result<Option<Metadata<'a>>, RunError> {
    let mut sections = crate::traps::custom_sections(module, memobits_entry_abi::LIBRARY_SECTION);
    let Some(bytes) = sections.next() else {
        return Ok(None);
    };
    if sections.next().is_some() {
        return Err(invalid("duplicate library export metadata"));
    }
    let records = memobits_entry_abi::LibraryMetadata::decode_all(bytes)
        .ok_or_else(|| invalid("invalid or unsupported library export metadata"))?;
    Ok(records
        .into_iter()
        .find(|record| record.alias == alias)
        .map(|record| record.outcome))
}

pub(crate) enum Application<'a> {
    Simple(Metadata<'a>),
    Aggregate(memobits_entry_abi::aggregate::Layout),
}
impl Application<'_> {
    pub(crate) fn read(self, memory: &[u8], address: u32, size: u32) -> Result<RunValue, RunError> {
        match self {
            Self::Simple(meta) => decode(meta, memory, address, size),
            Self::Aggregate(layout) => {
                if address < RESULT_ALIGNMENT
                    || !address.is_multiple_of(RESULT_ALIGNMENT)
                    || size != layout.size
                {
                    return Err(invalid("invalid aggregate result cell"));
                }
                let mut budget = 65536;
                aggregate_value(&layout, memory, address, &mut budget).map(RunValue::Aggregate)
            }
        }
    }
}

fn aggregate_value(
    layout: &memobits_entry_abi::aggregate::Layout,
    memory: &[u8],
    address: u32,
    budget: &mut usize,
) -> Result<EntrySuccess, RunError> {
    use memobits_entry_abi::aggregate::Kind;
    let bounds = || invalid("aggregate result outside memory or decode budget");
    *budget = budget.checked_sub(1).ok_or_else(bounds)?;
    let data = memory
        .get(address as usize..address.checked_add(layout.size).ok_or_else(bounds)? as usize)
        .ok_or_else(bounds)?;
    let word = |bytes: &[u8]| u32::from_le_bytes(bytes.try_into().unwrap());
    match &layout.kind {
        Kind::Leaf(tag) => {
            let scalar = Scalar::from_tag(*tag).ok_or_else(bounds)?;
            if scalar == Scalar::String {
                *budget = budget
                    .checked_sub(word(&data[4..8]) as usize)
                    .ok_or_else(bounds)?;
                decode_string(memory, data).map(EntrySuccess::String)
            } else {
                read_success(scalar, data)
            }
        }
        Kind::List(child) | Kind::Array(_, child) => {
            let (base, count) = if let Kind::Array(len, _) = layout.kind {
                (address, len)
            } else {
                let base = word(&data[..4]);
                let count = word(&data[4..8]);
                let header = word(&data[8..12]);
                if count > 0 {
                    if header == 0
                        || !header.is_multiple_of(4)
                        || header.checked_add(8) != Some(base)
                    {
                        return Err(bounds());
                    }
                    let capacity = word(
                        memory
                            .get(header as usize..header as usize + 4)
                            .ok_or_else(bounds)?,
                    );
                    if count.checked_mul(child.size).is_none_or(|n| n > capacity)
                        || base
                            .checked_add(capacity)
                            .is_none_or(|end| end as usize > memory.len())
                    {
                        return Err(bounds());
                    }
                }
                (base, count)
            };
            if count as usize > *budget {
                return Err(bounds());
            }
            let mut items = Vec::with_capacity(count as usize);
            for index in 0..count {
                items.push(aggregate_value(
                    child,
                    memory,
                    base + index * child.size,
                    budget,
                )?);
            }
            Ok(if matches!(layout.kind, Kind::List(_)) {
                EntrySuccess::List(items)
            } else {
                EntrySuccess::Tuple(items)
            })
        }
        Kind::Record(fields) | Kind::Tuple(fields) => {
            if matches!(layout.kind, Kind::Tuple(_)) {
                return fields
                    .iter()
                    .map(|(_, offset, child)| {
                        aggregate_value(child, memory, address + offset, budget)
                    })
                    .collect::<Result<_, _>>()
                    .map(EntrySuccess::Tuple);
            }
            fields
                .iter()
                .map(|(name, offset, child)| {
                    *budget = budget.checked_sub(name.len()).ok_or_else(bounds)?;
                    Ok((
                        name.clone(),
                        aggregate_value(child, memory, address + offset, budget)?,
                    ))
                })
                .collect::<Result<_, _>>()
                .map(EntrySuccess::Record)
        }
        Kind::Enum(width, cases) => {
            let mut tag = [0; 4];
            tag[..*width as usize].copy_from_slice(&data[..*width as usize]);
            let (name, payload) = cases
                .get(word(&tag) as usize)
                .ok_or_else(|| invalid("unknown aggregate enum tag"))?;
            *budget = budget.checked_sub(name.len()).ok_or_else(bounds)?;
            if cases.iter().all(|(_, value)| value.is_none()) {
                return Ok(EntrySuccess::Enum(name.clone()));
            }
            let value = payload
                .as_ref()
                .map(|(offset, child)| {
                    aggregate_value(child, memory, address + offset, budget).map(Box::new)
                })
                .transpose()?;
            Ok(EntrySuccess::Variant(name.clone(), value))
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{run, with_custom_section};
    use memobits_entry_abi::{ENTRY_EXPORT, MEMORY_EXPORT, SECTION};
    use wasm_encoder::{
        CodeSection, ConstExpr, DataSection, ExportKind, ExportSection, Function, FunctionSection,
        Instruction, MemorySection, MemoryType, Module, TypeSection, ValType,
    };

    #[test]
    fn string_entries_check_ranges_utf8_and_heap_capacity() {
        let mut memory = [0u8; 64];
        let read = |bytes: &[u8]| decode(Metadata::owned_string(), bytes, 16, 12);
        assert_eq!(read(&memory), Ok(RunValue::String(String::new())));
        memory[16] = 40;
        memory[20] = 2;
        memory[24] = 32;
        memory[32] = 2;
        memory[40..42].copy_from_slice("é".as_bytes());
        assert_eq!(read(&memory), Ok(RunValue::String("é".into())));
        memory[32] = 1;
        assert!(read(&memory).is_err());
        memory[24] = 0;
        memory[40] = 255;
        assert!(read(&memory).is_err());
        memory[16] = 63;
        assert!(read(&memory).is_err());
        memory[16..20].fill(255);
        assert!(read(&memory).is_err());
    }

    #[test]
    fn decodes_error_lists_from_guest_descriptors_and_checks_bounds() {
        let mut memory = vec![0; 64];
        memory[24..28].copy_from_slice(&2u32.to_le_bytes());
        memory[28..32].copy_from_slice(&3u32.to_le_bytes());
        memory[32..36].copy_from_slice(&7u32.to_le_bytes());
        let mut descriptor = Vec::new();
        descriptor.extend(24u32.to_le_bytes());
        descriptor.extend(3u32.to_le_bytes());
        descriptor.extend(8u32.to_le_bytes());
        assert!(matches!(
            read_error_list(&memory, &descriptor, Scalar::ListU32),
            Ok(EntrySuccess::List(items)) if items == vec![
                EntrySuccess::U32(2),
                EntrySuccess::U32(3),
                EntrySuccess::U32(7),
            ]
        ));

        descriptor[..4].copy_from_slice(&60u32.to_le_bytes());
        assert!(read_error_list(&memory, &descriptor, Scalar::ListU32).is_err());
        descriptor[..4].copy_from_slice(&24u32.to_le_bytes());
        descriptor[4..8].copy_from_slice(&20u32.to_le_bytes());
        assert!(read_error_list(&memory, &descriptor, Scalar::ListU32).is_err());

        let mut string_memory = vec![0; 64];
        string_memory[24..28].copy_from_slice(&48u32.to_le_bytes());
        string_memory[28..32].copy_from_slice(&5u32.to_le_bytes());
        string_memory[32..36].copy_from_slice(&40u32.to_le_bytes());
        string_memory[48..53].copy_from_slice("hello".as_bytes());
        let mut string_list = Vec::new();
        string_list.extend(24u32.to_le_bytes());
        string_list.extend(1u32.to_le_bytes());
        string_list.extend(36u32.to_le_bytes());
        assert!(matches!(
            read_error_list(&string_memory, &string_list, Scalar::ListString),
            Ok(EntrySuccess::List(items)) if items == vec![EntrySuccess::String("hello".into())]
        ));
        string_memory[28..32].copy_from_slice(&32u32.to_le_bytes());
        assert!(read_error_list(&string_memory, &string_list, Scalar::ListString).is_err());
        string_memory[28..32].copy_from_slice(&1u32.to_le_bytes());
        string_memory[48] = 0xff;
        assert!(read_error_list(&string_memory, &string_list, Scalar::ListString).is_err());

        let mut nested_memory = vec![0; 96];
        for (offset, value) in [
            (24, 56),
            (28, 2),
            (32, 80),
            (36, 64),
            (40, 1),
            (44, 84),
            (56, 7),
            (60, 8),
            (64, 9),
        ] {
            nested_memory[offset..offset + 4].copy_from_slice(&(value as u32).to_le_bytes());
        }
        let mut nested_list = Vec::new();
        nested_list.extend(24u32.to_le_bytes());
        nested_list.extend(2u32.to_le_bytes());
        nested_list.extend(88u32.to_le_bytes());
        assert!(matches!(
            read_error_list(&nested_memory, &nested_list, Scalar::List2U32),
            Ok(EntrySuccess::List(rows)) if rows == vec![
                EntrySuccess::List(vec![EntrySuccess::U32(7), EntrySuccess::U32(8)]),
                EntrySuccess::List(vec![EntrySuccess::U32(9)]),
            ]
        ));
        nested_memory[40..44].copy_from_slice(&20u32.to_le_bytes());
        assert!(read_error_list(&nested_memory, &nested_list, Scalar::List2U32).is_err());
    }

    fn metadata() -> Vec<u8> {
        Metadata {
            family: Family::Result,
            success: Scalar::Bool,
            payload_offset: 4,
            inner_offset: 0,
            size: 12,
            error_id: 1,
            error_name: "pkg::mod::ErrorType",
            error_fields: "",
        }
        .encode()
        .unwrap()
    }

    #[test]
    fn library_metadata_selects_only_the_exact_alias() {
        let record = memobits_entry_abi::LibraryMetadata {
            alias: "pkg::run",
            outcome: Metadata {
                family: Family::Result,
                success: Scalar::I32,
                payload_offset: 4,
                inner_offset: 0,
                size: 12,
                error_id: 3,
                error_name: "Error",
                error_fields: "",
            },
        };
        let section = memobits_entry_abi::LibraryMetadata::encode_all(&[record]).unwrap();
        let core = [0, b'a', b's', b'm', 1, 0, 0, 0];
        let module = with_custom_section(&core, memobits_entry_abi::LIBRARY_SECTION, &section);
        assert_eq!(
            library_metadata(&module, "pkg::run").unwrap(),
            Some(record.outcome)
        );
        assert_eq!(library_metadata(&module, "run").unwrap(), None);
    }

    fn guest<const N: usize>(
        address: u32,
        size: u32,
        result: [u8; N],
        export_memory: bool,
    ) -> Vec<u8> {
        let mut module = Module::new();
        let mut types = TypeSection::new();
        types.ty().function([], [ValType::I32, ValType::I32]);
        let mut functions = FunctionSection::new();
        functions.function(0);
        let mut memories = MemorySection::new();
        memories.memory(MemoryType {
            minimum: 1,
            maximum: Some(1),
            memory64: false,
            shared: false,
            page_size_log2: None,
        });
        let mut exports = ExportSection::new();
        exports.export(ENTRY_EXPORT, ExportKind::Func, 0);
        if export_memory {
            exports.export(MEMORY_EXPORT, ExportKind::Memory, 0);
        }
        let mut code = CodeSection::new();
        let mut adapter = Function::new([]);
        adapter
            .instruction(&Instruction::I32Const(address as i32))
            .instruction(&Instruction::I32Const(size as i32))
            .instruction(&Instruction::End);
        code.function(&adapter);
        let mut data = DataSection::new();
        data.active(0, &ConstExpr::i32_const(16), result);
        module
            .section(&types)
            .section(&functions)
            .section(&memories)
            .section(&exports)
            .section(&code)
            .section(&data);
        module.finish()
    }

    #[cfg(feature = "wasmtime")]
    #[test]
    fn wasmtime_and_wasmi_validate_entry_metadata_and_memory_equally() {
        let valid = metadata();
        let base = guest(16, 12, [0; 12], true);
        let attached = with_custom_section(&base, SECTION, &valid);
        let cases = [
            base,
            attached.clone(),
            with_custom_section(&attached, SECTION, &valid),
            with_custom_section(&guest(16, 12, [0; 12], false), SECTION, &valid),
            with_custom_section(&guest(3, 12, [0; 12], true), SECTION, &valid),
            with_custom_section(&guest(16, 11, [0; 12], true), SECTION, &valid),
            with_custom_section(&guest(16, 12, [0; 12], true), SECTION, &[0, 1, 2]),
        ];
        for bytes in cases {
            assert_eq!(
                run(&bytes, ENTRY_EXPORT),
                crate::exec_with_capabilities(
                    &bytes,
                    ENTRY_EXPORT,
                    &crate::RunOptions::default(),
                    &[]
                )
            );
        }
    }

    #[test]
    fn validates_entry_metadata_before_reading_guest_results() {
        let module = guest(16, 12, [0; 12], true);
        let valid = metadata();
        let attach = |bytes: &[u8]| with_custom_section(&module, SECTION, bytes);
        assert_eq!(
            run(&attach(&valid), ENTRY_EXPORT),
            Ok(crate::RunValue::Outcome(EntryOutcome::Ok(
                EntrySuccess::Bool(false)
            )))
        );
        let mut version_two = valid.clone();
        version_two[0] = 2;
        assert!(matches!(
            run(&attach(&version_two), ENTRY_EXPORT),
            Err(RunError::EntryAbi(_))
        ));
        assert!(matches!(
            run(&module, ENTRY_EXPORT),
            Err(RunError::Signature(_))
        ));
        let duplicate = with_custom_section(&attach(&valid), SECTION, &valid);
        assert_eq!(
            run(&duplicate, ENTRY_EXPORT),
            Err(invalid("duplicate entry metadata"))
        );

        let mut bad = vec![valid[..9].to_vec(), vec![0; 8192]];
        for (index, value) in [
            (0, 0),
            (0, 1),
            (1, 9),
            (2, 0),
            (3, 3),
            (4, 1),
            (5, 8),
            (9, 0),
            (13, 255),
        ] {
            let mut modified = valid.clone();
            modified[index] = value;
            bad.push(modified);
        }
        for name in ["bad\nname", "\x1b[2J", "bad\u{2028}name"] {
            let mut injected = valid[..13].to_vec();
            injected.extend(name.as_bytes());
            bad.push(injected);
        }
        for metadata in bad {
            assert_eq!(
                run(&attach(&metadata), ENTRY_EXPORT),
                Err(invalid("invalid or unsupported entry metadata"))
            );
        }
    }

    #[test]
    fn decodes_optional_result_entries() {
        let optional = Metadata {
            family: Family::OptionalResult,
            success: Scalar::Bool,
            payload_offset: 4,
            inner_offset: 1,
            size: 12,
            error_id: 1,
            error_name: "pkg::mod::ErrorType",
            error_fields: "",
        }
        .encode()
        .unwrap();
        let run_guest = |result: [u8; 12]| {
            let module = guest(16, 12, result, true);
            run(
                &with_custom_section(&module, SECTION, &optional),
                ENTRY_EXPORT,
            )
        };
        let mut result = [0; 12];
        result[5] = 1;
        assert_eq!(
            run_guest(result),
            Ok(crate::RunValue::Outcome(EntryOutcome::OkSome(
                EntrySuccess::Bool(true)
            )))
        );
        assert_eq!(
            EntryOutcome::OkSome(EntrySuccess::Bool(true)).to_string(),
            "Ok(Some(bool(true)))"
        );
        result[4] = 1;
        assert_eq!(
            run_guest(result),
            Ok(crate::RunValue::Outcome(EntryOutcome::OkNone))
        );
        assert_eq!(EntryOutcome::OkNone.to_string(), "Ok(None)");
        result[4] = 2;
        assert_eq!(run_guest(result), Err(invalid("unknown optional tag")));
        // A `T ! E` metadata block cannot carry an inner offset.
        let mut bad = optional.clone();
        bad[1] = 1;
        let module = guest(16, 12, [0; 12], true);
        assert_eq!(
            run(&with_custom_section(&module, SECTION, &bad), ENTRY_EXPORT),
            Err(invalid("invalid or unsupported entry metadata"))
        );
    }

    #[test]
    fn validates_standalone_option_metadata_and_payload() {
        let metadata = Metadata {
            family: Family::Option,
            success: Scalar::Char,
            payload_offset: 4,
            inner_offset: 0,
            size: 12,
            error_id: 0,
            error_name: "",
            error_fields: "",
        }
        .encode()
        .unwrap();
        for (tag, payload, expected) in [
            (
                0,
                0x1F980_u32,
                Ok(RunValue::Option(Some(EntrySuccess::Char('🦀')))),
            ),
            (1, 0xD800, Ok(RunValue::Option(None))),
            (0, 0xD800, Err(invalid("invalid char success payload"))),
            (0, 0x110000, Err(invalid("invalid char success payload"))),
            (2, 42, Err(invalid("unknown optional tag"))),
        ] {
            let mut result = [0; 12];
            result[0] = tag;
            result[4..8].copy_from_slice(&payload.to_le_bytes());
            let bytes = with_custom_section(&guest(16, 12, result, true), SECTION, &metadata);
            assert_eq!(run(&bytes, ENTRY_EXPORT), expected);
            #[cfg(feature = "wasmtime")]
            assert_eq!(
                crate::exec_with_capabilities(
                    &bytes,
                    ENTRY_EXPORT,
                    &crate::RunOptions::default(),
                    &[]
                ),
                expected
            );
        }
        let mut bool_metadata = Metadata::decode(&metadata).unwrap();
        bool_metadata.success = Scalar::Bool;
        bool_metadata.payload_offset = 1;
        let bool_metadata = bool_metadata.encode().unwrap();
        let mut result = [0; 12];
        result[1] = 2;
        let bytes = with_custom_section(&guest(16, 12, result, true), SECTION, &bool_metadata);
        assert_eq!(
            run(&bytes, ENTRY_EXPORT),
            Err(invalid("invalid bool success payload"))
        );
        #[cfg(feature = "wasmtime")]
        assert_eq!(
            crate::exec_with_capabilities(&bytes, ENTRY_EXPORT, &crate::RunOptions::default(), &[]),
            Err(invalid("invalid bool success payload"))
        );
        let bad_size = with_custom_section(&guest(16, 11, [0; 12], true), SECTION, &metadata);
        assert_eq!(
            run(&bad_size, ENTRY_EXPORT),
            Err(invalid("returned size differs from entry metadata"))
        );
    }

    #[test]
    fn validates_nested_scalar_option_tags_and_decodes_all_three_values() {
        let metadata = Metadata {
            family: Family::NestedOption,
            success: Scalar::I32,
            payload_offset: 4,
            inner_offset: 4,
            size: 12,
            error_id: 0,
            error_name: "",
            error_fields: "",
        }
        .encode()
        .unwrap();
        let run_guest = |result: [u8; 12]| {
            let bytes = with_custom_section(&guest(16, 12, result, true), SECTION, &metadata);
            let expected = run(&bytes, ENTRY_EXPORT);
            #[cfg(feature = "wasmtime")]
            assert_eq!(
                crate::exec_with_capabilities(
                    &bytes,
                    ENTRY_EXPORT,
                    &crate::RunOptions::default(),
                    &[]
                ),
                expected
            );
            expected
        };
        let mut outer_none = [0; 12];
        outer_none[0] = 1;
        assert_eq!(run_guest(outer_none), Ok(RunValue::NestedOption(None)));

        let mut inner_none = [0; 12];
        inner_none[4] = 1;
        assert_eq!(
            run_guest(inner_none),
            Ok(RunValue::NestedOption(Some(None)))
        );

        let mut some_value = [0; 12];
        some_value[8..12].copy_from_slice(&42_i32.to_le_bytes());
        assert_eq!(
            run_guest(some_value),
            Ok(RunValue::NestedOption(Some(Some(EntrySuccess::I32(42)))))
        );

        let mut invalid_outer = [0; 12];
        invalid_outer[0] = 2;
        assert_eq!(
            run_guest(invalid_outer),
            Err(invalid("unknown optional tag"))
        );
        let mut invalid_inner = [0; 12];
        invalid_inner[4] = 2;
        assert_eq!(
            run_guest(invalid_inner),
            Err(invalid("unknown nested optional tag"))
        );
    }

    #[test]
    fn decodes_nested_i64_option_with_its_wide_layout() {
        let metadata = Metadata {
            family: Family::NestedOption,
            success: Scalar::I64,
            payload_offset: 8,
            inner_offset: 8,
            size: 24,
            error_id: 0,
            error_name: "",
            error_fields: "",
        }
        .encode()
        .unwrap();
        let mut result = [0; 24];
        result[16..24].copy_from_slice(&4_294_967_297_i64.to_le_bytes());
        let bytes = with_custom_section(&guest(16, 24, result, true), SECTION, &metadata);
        let expected = Ok(RunValue::NestedOption(Some(Some(EntrySuccess::I64(
            4_294_967_297,
        )))));
        assert_eq!(run(&bytes, ENTRY_EXPORT), expected);
        #[cfg(feature = "wasmtime")]
        assert_eq!(
            crate::exec_with_capabilities(&bytes, ENTRY_EXPORT, &crate::RunOptions::default(), &[]),
            expected
        );
    }

    #[test]
    fn decodes_three_level_options_and_checks_only_active_tags() {
        let metadata = Metadata {
            family: Family::NestedOption,
            success: Scalar::I16,
            payload_offset: 2,
            inner_offset: 4,
            size: 8,
            error_id: 0,
            error_name: "",
            error_fields: "",
        }
        .encode()
        .unwrap();
        let run_guest = |result: [u8; 8]| {
            let bytes = with_custom_section(&guest(16, 8, result, true), SECTION, &metadata);
            run(&bytes, ENTRY_EXPORT)
        };
        let mut inner_none = [0; 8];
        inner_none[2] = 1;
        assert_eq!(
            run_guest(inner_none),
            Ok(RunValue::DeepOption {
                some_depth: 1,
                value: None
            })
        );
        let mut deepest_none = [0; 8];
        deepest_none[4] = 1;
        assert_eq!(
            run_guest(deepest_none),
            Ok(RunValue::DeepOption {
                some_depth: 2,
                value: None
            })
        );
        let mut some_value = [0; 8];
        some_value[6..8].copy_from_slice(&42_i16.to_le_bytes());
        assert_eq!(
            run_guest(some_value),
            Ok(RunValue::DeepOption {
                some_depth: 3,
                value: Some(EntrySuccess::I16(42))
            })
        );
        let mut invalid_active_tag = [0; 8];
        invalid_active_tag[4] = 2;
        assert_eq!(
            run_guest(invalid_active_tag),
            Err(invalid("unknown nested optional tag"))
        );
        let mut ignored_inactive_tag = [0; 8];
        ignored_inactive_tag[0] = 1;
        ignored_inactive_tag[4] = 9;
        assert!(matches!(
            run_guest(ignored_inactive_tag),
            Ok(RunValue::DeepOption {
                some_depth: 0,
                value: None
            })
        ));
    }

    #[test]
    fn validates_char_outcome_payloads() {
        for (family, inner) in [(Family::Result, 0), (Family::OptionalResult, 4)] {
            let metadata = Metadata {
                family,
                success: Scalar::Char,
                payload_offset: 4,
                inner_offset: inner,
                size: 12,
                error_id: 1,
                error_name: "Error",
                error_fields: "",
            }
            .encode()
            .unwrap();
            for (value, expected) in [
                (0, Some('\0')),
                (0xE9, Some('é')),
                (0x10FFFF, char::from_u32(0x10FFFF)),
                (0xD800, None),
                (0xDFFF, None),
                (0x110000, None),
            ] {
                let mut result = [0; 12];
                let offset = 4 + usize::from(inner);
                result[offset..offset + 4].copy_from_slice(&u32::to_le_bytes(value));
                let bytes = with_custom_section(&guest(16, 12, result, true), SECTION, &metadata);
                let expected = match expected {
                    Some(value) => Ok(crate::RunValue::Outcome(match family {
                        Family::Result => EntryOutcome::Ok(EntrySuccess::Char(value)),
                        Family::OptionalResult => EntryOutcome::OkSome(EntrySuccess::Char(value)),
                        Family::Option | Family::NestedOption | Family::OwnedString => {
                            unreachable!()
                        }
                    })),
                    None => Err(invalid("invalid char success payload")),
                };
                assert_eq!(run(&bytes, ENTRY_EXPORT), expected);
                #[cfg(feature = "wasmtime")]
                assert_eq!(
                    crate::exec_with_capabilities(
                        &bytes,
                        ENTRY_EXPORT,
                        &crate::RunOptions::default(),
                        &[]
                    ),
                    expected
                );
            }
            // Inactive success storage is not a character and must not be validated.
            let mut error = [0; 12];
            error[0] = 1;
            error[4..8].copy_from_slice(&1_u32.to_le_bytes());
            error[8..12].copy_from_slice(&0xD800_u32.to_le_bytes());
            let bytes = with_custom_section(&guest(16, 12, error, true), SECTION, &metadata);
            assert_eq!(
                run(&bytes, ENTRY_EXPORT),
                Ok(crate::RunValue::Outcome(EntryOutcome::Err(ReturnedError {
                    type_name: "Error".into(),
                    code: 0xD800,
                    fields: Vec::new(),
                })))
            );
            if family == Family::OptionalResult {
                let mut none = [0; 12];
                none[4] = 1;
                none[8..12].copy_from_slice(&0xD800_u32.to_le_bytes());
                let bytes = with_custom_section(&guest(16, 12, none, true), SECTION, &metadata);
                assert_eq!(
                    run(&bytes, ENTRY_EXPORT),
                    Ok(crate::RunValue::Outcome(EntryOutcome::OkNone))
                );
            }
        }
        assert_eq!(EntrySuccess::Char('é').to_string(), "char('é')");
    }

    #[test]
    fn validates_adapter_signature_and_memory_ranges_and_tags() {
        let valid = metadata();
        let run_guest = |address, size, result, export_memory| {
            let module = guest(address, size, result, export_memory);
            run(&with_custom_section(&module, SECTION, &valid), ENTRY_EXPORT)
        };
        for (address, size) in [
            (0, 12),
            (17, 12),
            (65536, 12),
            (u32::MAX - 15, 12),
            (16, 4),
            (16, u32::MAX),
        ] {
            assert!(matches!(
                run_guest(address, size, [0; 12], true),
                Err(RunError::EntryAbi(_))
            ));
        }
        let mut oversized = valid.clone();
        oversized[5..9].copy_from_slice(&(u32::MAX - 3).to_le_bytes());
        let module = guest(16, u32::MAX - 3, [0; 12], true);
        assert_eq!(
            run(
                &with_custom_section(&module, SECTION, &oversized),
                ENTRY_EXPORT
            ),
            Err(invalid("entry result is outside guest memory"))
        );
        assert_eq!(
            run_guest(16, 12, [0; 12], false),
            Err(invalid("missing 32-bit entry memory export"))
        );

        let mut result = [0; 12];
        result[0] = 3;
        assert_eq!(
            run_guest(16, 12, result, true),
            Err(invalid("unknown entry outcome tag"))
        );
        result[0] = 0;
        result[4] = 2;
        assert_eq!(
            run_guest(16, 12, result, true),
            Err(invalid("invalid bool success payload"))
        );
        result[0] = 1;
        assert_eq!(
            run_guest(16, 12, result, true),
            Err(invalid("unrecognized concrete error identity"))
        );

        let mut module = Module::new();
        let mut types = TypeSection::new();
        types.ty().function([], []);
        let mut functions = FunctionSection::new();
        functions.function(0);
        let mut exports = ExportSection::new();
        exports.export(ENTRY_EXPORT, ExportKind::Func, 0);
        let mut code = CodeSection::new();
        let mut adapter = Function::new([]);
        adapter.instruction(&Instruction::End);
        code.function(&adapter);
        module
            .section(&types)
            .section(&functions)
            .section(&exports)
            .section(&code);
        assert_eq!(
            run(
                &with_custom_section(&module.finish(), SECTION, &valid),
                ENTRY_EXPORT
            ),
            Err(invalid("unexpected entry function signature"))
        );
    }
}
