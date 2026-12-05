//! Private wire format shared by the Wasm backend and runner.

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
/// extends scalar nested options to sixteen levels. Version 7 allows dotted
/// field paths for nested Error records. Version 8 describes primitive Lists
/// in Error fields. Version 9 adds `List<String>` Error fields.
const VERSION: u8 = 9;
pub const MAX_NESTED_OPTION_DEPTH: u32 = 16;
const HEADER_BYTES: usize = 13;
const MAX_NAME_BYTES: usize = 4096;
const LIBRARY_VERSION: u8 = 1;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Family {
    /// `T ! E`: tag 0 is `Ok(T)`, tag 1 is `Err(E)`.
    Result,
    /// `T ?! E` (`Result<Option<T>, E>`): the `Ok` payload is an optional cell
    /// whose tag (0 = `Some`, 1 = `None`) sits at `payload_offset`.
    OptionalResult,
    /// `T?`: tag 0 is `Some(T)`, tag 1 is `None`.
    Option,
    /// `(i32?)?`: outer and inner tags are each 0 = `Some`, 1 = `None`.
    NestedOption,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum Scalar {
    Bool = 1,
    I8 = 2,
    I16 = 3,
    I32 = 4,
    I64 = 5,
    U8 = 6,
    U16 = 7,
    U32 = 8,
    U64 = 9,
    F32 = 10,
    F64 = 11,
    Char = 12,
    Unit = 13,
    String = 14,
    ListBool = 15,
    ListChar = 16,
    ListI8 = 17,
    ListI16 = 18,
    ListI32 = 19,
    ListI64 = 20,
    ListU8 = 21,
    ListU16 = 22,
    ListU32 = 23,
    ListU64 = 24,
    ListF32 = 25,
    ListF64 = 26,
    ListString = 27,
}

impl Scalar {
    fn from_tag(tag: u8) -> Option<Self> {
        Some(match tag {
            1 => Self::Bool,
            2 => Self::I8,
            3 => Self::I16,
            4 => Self::I32,
            5 => Self::I64,
            6 => Self::U8,
            7 => Self::U16,
            8 => Self::U32,
            9 => Self::U64,
            10 => Self::F32,
            11 => Self::F64,
            12 => Self::Char,
            13 => Self::Unit,
            14 => Self::String,
            15 => Self::ListBool,
            16 => Self::ListChar,
            17 => Self::ListI8,
            18 => Self::ListI16,
            19 => Self::ListI32,
            20 => Self::ListI64,
            21 => Self::ListU8,
            22 => Self::ListU16,
            23 => Self::ListU32,
            24 => Self::ListU64,
            25 => Self::ListF32,
            26 => Self::ListF64,
            27 => Self::ListString,
            _ => return None,
        })
    }

    pub fn width(self) -> u32 {
        match self {
            Self::Bool | Self::I8 | Self::U8 => 1,
            Self::I16 | Self::U16 => 2,
            Self::I32 | Self::U32 | Self::F32 | Self::Char => 4,
            Self::I64 | Self::U64 | Self::F64 => 8,
            Self::Unit => 0,
            Self::String
            | Self::ListBool
            | Self::ListChar
            | Self::ListI8
            | Self::ListI16
            | Self::ListI32
            | Self::ListI64
            | Self::ListU8
            | Self::ListU16
            | Self::ListU32
            | Self::ListU64
            | Self::ListF32
            | Self::ListF64 => 12,
            Self::ListString => 12,
        }
    }

    /// Width of this field in the canonical WIT record representation.
    pub fn canonical_width(self) -> u32 {
        match self {
            Self::String
            | Self::ListBool
            | Self::ListChar
            | Self::ListI8
            | Self::ListI16
            | Self::ListI32
            | Self::ListI64
            | Self::ListU8
            | Self::ListU16
            | Self::ListU32
            | Self::ListU64
            | Self::ListF32
            | Self::ListF64 => 8,
            Self::ListString => 8,
            _ => self.width(),
        }
    }

    /// Alignment of this field in both the Memobits and canonical layouts.
    pub fn align(self) -> u32 {
        match self {
            Self::Bool | Self::I8 | Self::U8 => 1,
            Self::I16 | Self::U16 => 2,
            Self::I64 | Self::U64 | Self::F64 => 8,
            Self::Unit => 1,
            Self::I32
            | Self::U32
            | Self::F32
            | Self::Char
            | Self::String
            | Self::ListBool
            | Self::ListChar
            | Self::ListI8
            | Self::ListI16
            | Self::ListI32
            | Self::ListI64
            | Self::ListU8
            | Self::ListU16
            | Self::ListU32
            | Self::ListU64
            | Self::ListF32
            | Self::ListF64 => 4,
            Self::ListString => 4,
        }
    }

    pub fn list_element(self) -> Option<Self> {
        Some(match self {
            Self::ListBool => Self::Bool,
            Self::ListChar => Self::Char,
            Self::ListI8 => Self::I8,
            Self::ListI16 => Self::I16,
            Self::ListI32 => Self::I32,
            Self::ListI64 => Self::I64,
            Self::ListU8 => Self::U8,
            Self::ListU16 => Self::U16,
            Self::ListU32 => Self::U32,
            Self::ListU64 => Self::U64,
            Self::ListF32 => Self::F32,
            Self::ListF64 => Self::F64,
            Self::ListString => Self::String,
            _ => return None,
        })
    }

    pub fn as_list(self) -> Option<Self> {
        Some(match self {
            Self::Bool => Self::ListBool,
            Self::Char => Self::ListChar,
            Self::I8 => Self::ListI8,
            Self::I16 => Self::ListI16,
            Self::I32 => Self::ListI32,
            Self::I64 => Self::ListI64,
            Self::U8 => Self::ListU8,
            Self::U16 => Self::ListU16,
            Self::U32 => Self::ListU32,
            Self::U64 => Self::ListU64,
            Self::F32 => Self::ListF32,
            Self::F64 => Self::ListF64,
            Self::String => Self::ListString,
            _ => return None,
        })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Metadata<'a> {
    pub family: Family,
    pub success: Scalar,
    pub payload_offset: u8,
    /// Offset of the inner payload for `OptionalResult` or a nested option;
    /// zero otherwise.
    pub inner_offset: u8,
    pub size: u32,
    pub error_id: u32,
    pub error_name: &'a str,
    /// Optional semicolon-separated `name,scalar,source_offset,canonical_offset`
    /// entries for supported fields in the declared Error record.
    pub error_fields: &'a str,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ErrorField<'a> {
    pub name: &'a str,
    pub scalar: Scalar,
    pub source_offset: u32,
    pub canonical_offset: u32,
}

pub fn parse_error_fields(fields: &str) -> Option<Vec<ErrorField<'_>>> {
    if fields.is_empty() {
        return Some(Vec::new());
    }
    fields
        .split(';')
        .map(|field| {
            let parts = field.split(',').collect::<Vec<_>>();
            let [name, scalar, source_offset, canonical_offset] = parts.as_slice() else {
                return None;
            };
            Some(ErrorField {
                name,
                scalar: Scalar::from_tag(scalar.parse().ok()?)?,
                source_offset: source_offset.parse().ok()?,
                canonical_offset: canonical_offset.parse().ok()?,
            })
        })
        .collect()
}

impl<'a> Metadata<'a> {
    pub fn encode(self) -> Option<Vec<u8>> {
        if !self.valid_for_version(VERSION) {
            return None;
        }
        let family = match self.family {
            Family::Result => 1,
            Family::OptionalResult => 2,
            Family::Option => 3,
            Family::NestedOption => 4,
        };
        let mut bytes = vec![
            VERSION,
            family,
            self.success as u8,
            self.payload_offset,
            self.inner_offset,
        ];
        bytes.extend(self.size.to_le_bytes());
        bytes.extend(self.error_id.to_le_bytes());
        bytes.extend(self.error_name.as_bytes());
        if !self.error_fields.is_empty() {
            bytes.push(0);
            bytes.extend(self.error_fields.as_bytes());
        }
        Some(bytes)
    }

    pub fn decode(bytes: &'a [u8]) -> Option<Self> {
        if !(HEADER_BYTES..=HEADER_BYTES + MAX_NAME_BYTES * 2 + 1).contains(&bytes.len()) {
            return None;
        }
        let [version, family, scalar, payload_offset, inner_offset] = bytes[..5] else {
            return None;
        };
        if !(2..=VERSION).contains(&version) {
            return None;
        }
        let body = &bytes[HEADER_BYTES..];
        let (error_name, error_fields) = if version >= 5 {
            match body.iter().position(|byte| *byte == 0) {
                Some(split) => (
                    std::str::from_utf8(&body[..split]).ok()?,
                    std::str::from_utf8(&body[split + 1..]).ok()?,
                ),
                None => (std::str::from_utf8(body).ok()?, ""),
            }
        } else {
            (std::str::from_utf8(body).ok()?, "")
        };
        let metadata = Self {
            family: match family {
                1 => Family::Result,
                2 => Family::OptionalResult,
                3 => Family::Option,
                4 if version >= 3 => Family::NestedOption,
                _ => return None,
            },
            success: Scalar::from_tag(scalar)?,
            payload_offset,
            inner_offset,
            size: u32::from_le_bytes(bytes[5..9].try_into().ok()?),
            error_id: u32::from_le_bytes(bytes[9..13].try_into().ok()?),
            error_name,
            error_fields,
        };
        if metadata.success == Scalar::Unit && version < 4 {
            return None;
        }
        if metadata.family == Family::NestedOption && version < 4 && metadata.success != Scalar::I32
        {
            return None;
        }
        if metadata.family == Family::NestedOption
            && version < 6
            && (u32::from(metadata.payload_offset) + u32::from(metadata.inner_offset))
                / metadata.success.width().max(1)
                != 2
        {
            return None;
        }
        metadata.valid_for_version(version).then_some(metadata)
    }

    fn valid_for_version(self, version: u8) -> bool {
        let offset = u32::from(self.payload_offset);
        if self.success.list_element().is_some() {
            return false;
        }
        if self.family == Family::NestedOption {
            let width = self.success.width();
            let nested_payload_offset = u32::from(self.inner_offset);
            let depth = (offset + nested_payload_offset) / width.max(1);
            return width != 0
                && u32::from(self.payload_offset) == width
                && nested_payload_offset >= width
                && nested_payload_offset.is_multiple_of(width)
                && (2..=MAX_NESTED_OPTION_DEPTH).contains(&depth)
                && self.size == width * (depth + 1)
                && self.error_id == 0
                && self.error_name.is_empty()
                && self.error_fields.is_empty();
        }
        if self.success == Scalar::Unit {
            return self.family == Family::Result
                && self.payload_offset == 4
                && self.inner_offset == 0
                && self.size >= 4 + ERROR_ID_BYTES + 4
                && self.size.is_multiple_of(4)
                && self.error_id != 0
                && (1..=MAX_NAME_BYTES).contains(&self.error_name.len())
                && !self
                    .error_name
                    .chars()
                    .any(|ch| ch.is_control() || matches!(ch, '\u{2028}' | '\u{2029}'))
                && valid_error_fields(
                    self.error_fields,
                    self.size - u32::from(self.payload_offset),
                    version >= 7,
                    version >= 8,
                    version >= 9,
                );
        }
        if self.family == Family::Option {
            return offset == self.success.width()
                && self.inner_offset == 0
                && self.size >= offset + self.success.width()
                && self.size.is_multiple_of(offset)
                && self.error_id == 0
                && self.error_name.is_empty()
                && self.error_fields.is_empty();
        }
        matches!(offset, 4 | 8)
            && offset >= self.success.width()
            && match self.family {
                Family::Result => self.inner_offset == 0,
                Family::OptionalResult => {
                    u32::from(self.inner_offset) == self.success.width()
                        && self.size >= offset + u32::from(self.inner_offset) + self.success.width()
                }
                Family::Option | Family::NestedOption => unreachable!("handled above"),
            }
            && self.size >= offset + ERROR_ID_BYTES + 4
            && self.size.is_multiple_of(offset)
            && self.error_id != 0
            && (1..=MAX_NAME_BYTES).contains(&self.error_name.len())
            && !self
                .error_name
                .chars()
                .any(|ch| ch.is_control() || matches!(ch, '\u{2028}' | '\u{2029}'))
            && valid_error_fields(
                self.error_fields,
                self.size - offset,
                version >= 7,
                version >= 8,
                version >= 9,
            )
    }
}

fn valid_error_fields(
    fields: &str,
    result_size: u32,
    allow_nested_paths: bool,
    allow_lists: bool,
    allow_string_lists: bool,
) -> bool {
    if fields.is_empty() {
        return true;
    }
    if fields.len() > MAX_NAME_BYTES {
        return false;
    }
    let mut names = std::collections::HashSet::new();
    let mut saw_code = false;
    let mut previous_source_end = ERROR_ID_BYTES;
    let mut previous_canonical_end = 0;
    let canonical_limit = result_size.saturating_sub(ERROR_ID_BYTES);
    for field in fields.split(';') {
        let parts = field.split(',').collect::<Vec<_>>();
        let [name, scalar, source, canonical] = parts.as_slice() else {
            return false;
        };
        let Some(scalar) = scalar.parse::<u8>().ok().and_then(Scalar::from_tag) else {
            return false;
        };
        if scalar.list_element().is_some() && !allow_lists {
            return false;
        }
        if scalar == Scalar::ListString && !allow_string_lists {
            return false;
        }
        let (Ok(source), Ok(canonical)) = (source.parse::<u32>(), canonical.parse::<u32>()) else {
            return false;
        };
        let width = scalar.width();
        let canonical_width = scalar.canonical_width();
        let align = scalar.align();
        if name.is_empty()
            || (!allow_nested_paths && name.contains('.'))
            || name.split('.').any(|part| {
                part.is_empty()
                    || part
                        .bytes()
                        .any(|byte| !(byte.is_ascii_alphanumeric() || byte == b'_'))
            })
            || width == 0
            || !source.is_multiple_of(align)
            || !canonical.is_multiple_of(align)
            || source
                .checked_add(width)
                .is_none_or(|end| end > result_size)
            || source < previous_source_end
            || canonical < previous_canonical_end
            || canonical
                .checked_add(canonical_width)
                .is_none_or(|end| end > canonical_limit)
            || !names.insert(*name)
        {
            return false;
        }
        if names.len() == 1 && *name != "code" {
            return false;
        }
        if *name == "code" {
            if scalar != Scalar::U32 || source != ERROR_ID_BYTES || canonical != 0 {
                return false;
            }
            saw_code = true;
        }
        previous_source_end = source + width;
        previous_canonical_end = canonical + canonical_width;
    }
    saw_code
}

/// Outcome adapter metadata bound to one exact core Wasm export alias.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LibraryMetadata<'a> {
    pub alias: &'a str,
    pub outcome: Metadata<'a>,
}

impl<'a> LibraryMetadata<'a> {
    /// Encode a whole library export table. Each entry contains an exact alias
    /// and a normal outcome record, so names cannot accidentally share ABI
    /// metadata.
    pub fn encode_all(items: &[Self]) -> Option<Vec<u8>> {
        let count: u16 = items.len().try_into().ok()?;
        let mut bytes = vec![LIBRARY_VERSION];
        bytes.extend(count.to_le_bytes());
        for (index, item) in items.iter().enumerate() {
            if item.alias.is_empty()
                || item.alias.len() > MAX_NAME_BYTES
                || item.alias.bytes().any(|byte| byte == 0)
                || items[..index]
                    .iter()
                    .any(|previous| previous.alias == item.alias)
            {
                return None;
            }
            let alias_len: u16 = item.alias.len().try_into().ok()?;
            if item.outcome.family == Family::NestedOption {
                return None;
            }
            let encoded = item.outcome.encode()?;
            let outcome_len: u16 = encoded.len().try_into().ok()?;
            bytes.extend(alias_len.to_le_bytes());
            bytes.extend(item.alias.as_bytes());
            bytes.extend(outcome_len.to_le_bytes());
            bytes.extend(encoded);
        }
        Some(bytes)
    }

    /// Decode a library export table, rejecting unsupported versions,
    /// malformed records, duplicate aliases, and trailing bytes.
    pub fn decode_all(bytes: &'a [u8]) -> Option<Vec<Self>> {
        if bytes.len() < 3 || bytes[0] != LIBRARY_VERSION {
            return None;
        }
        let count = u16::from_le_bytes(bytes[1..3].try_into().ok()?) as usize;
        if count > bytes.len().saturating_sub(3) / 6 {
            return None;
        }
        let mut cursor = 3;
        let mut items = Vec::with_capacity(count.min(256));
        let mut aliases = std::collections::HashSet::with_capacity(count.min(256));
        for _ in 0..count {
            let alias_len = read_u16(bytes, &mut cursor)? as usize;
            if alias_len == 0 || alias_len > MAX_NAME_BYTES {
                return None;
            }
            let alias = std::str::from_utf8(take(bytes, &mut cursor, alias_len)?).ok()?;
            if alias.bytes().any(|byte| byte == 0) || !aliases.insert(alias) {
                return None;
            }
            let outcome_len = read_u16(bytes, &mut cursor)? as usize;
            let outcome_bytes = take(bytes, &mut cursor, outcome_len)?;
            let outcome = Metadata::decode(outcome_bytes)?;
            if outcome.family == Family::NestedOption {
                return None;
            }
            items.push(Self { alias, outcome });
        }
        (cursor == bytes.len()).then_some(items)
    }
}

fn take<'a>(bytes: &'a [u8], cursor: &mut usize, len: usize) -> Option<&'a [u8]> {
    let end = cursor.checked_add(len)?;
    let result = bytes.get(*cursor..end)?;
    *cursor = end;
    Some(result)
}

fn read_u16(bytes: &[u8], cursor: &mut usize) -> Option<u16> {
    Some(u16::from_le_bytes(take(bytes, cursor, 2)?.try_into().ok()?))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn standalone_option_metadata_round_trips_and_rejects_invalid_shapes() {
        for scalar in [Scalar::Bool, Scalar::I16, Scalar::Char, Scalar::I64] {
            let width = scalar.width();
            let metadata = Metadata {
                family: Family::Option,
                success: scalar,
                payload_offset: width as u8,
                inner_offset: 0,
                size: width * 2,
                error_id: 0,
                error_name: "",
                error_fields: "",
            };
            let encoded = metadata.encode().unwrap();
            assert_eq!(encoded.len(), HEADER_BYTES);
            assert_eq!(Metadata::decode(&encoded), Some(metadata));
            assert!(Metadata {
                error_id: 1,
                ..metadata
            }
            .encode()
            .is_none());
            assert!(Metadata {
                error_name: "Error",
                error_fields: "",
                ..metadata
            }
            .encode()
            .is_none());
            assert!(Metadata {
                inner_offset: 1,
                ..metadata
            }
            .encode()
            .is_none());
            assert!(Metadata {
                size: width,
                ..metadata
            }
            .encode()
            .is_none());
        }
    }

    #[test]
    fn nested_scalar_option_metadata_round_trips_supported_layouts() {
        for success in [
            Scalar::Bool,
            Scalar::I8,
            Scalar::I16,
            Scalar::I32,
            Scalar::I64,
            Scalar::U8,
            Scalar::U16,
            Scalar::U32,
            Scalar::U64,
            Scalar::F32,
            Scalar::F64,
            Scalar::Char,
        ] {
            let width = success.width() as u8;
            let metadata = Metadata {
                family: Family::NestedOption,
                success,
                payload_offset: width,
                inner_offset: width,
                size: u32::from(width) * 3,
                error_id: 0,
                error_name: "",
                error_fields: "",
            };
            let encoded = metadata.encode().unwrap();
            assert_eq!(encoded[0], VERSION);
            assert_eq!(Metadata::decode(&encoded), Some(metadata));
            for invalid in [
                Metadata {
                    success: Scalar::Unit,
                    ..metadata
                },
                Metadata {
                    payload_offset: width.saturating_add(1),
                    ..metadata
                },
                Metadata {
                    inner_offset: width.saturating_add(1),
                    ..metadata
                },
                Metadata {
                    size: metadata.size + 1,
                    ..metadata
                },
                Metadata {
                    error_id: 1,
                    ..metadata
                },
            ] {
                assert!(invalid.encode().is_none());
            }
            let mut invalid_version = encoded.clone();
            invalid_version[0] = 2;
            assert!(Metadata::decode(&invalid_version).is_none());
            let mut legacy_nested = encoded.clone();
            legacy_nested[0] = 3;
            assert_eq!(
                Metadata::decode(&legacy_nested).is_some(),
                success == Scalar::I32
            );
            let mut legacy_nested_v4 = encoded.clone();
            legacy_nested_v4[0] = 4;
            assert_eq!(Metadata::decode(&legacy_nested_v4), Some(metadata));
        }
    }

    #[test]
    fn deep_nested_option_metadata_is_bounded_and_versioned() {
        let success = Scalar::I64;
        let width = success.width();
        for depth in 2..=MAX_NESTED_OPTION_DEPTH {
            let metadata = Metadata {
                family: Family::NestedOption,
                success,
                payload_offset: width as u8,
                inner_offset: ((depth - 1) * width) as u8,
                size: (depth + 1) * width,
                error_id: 0,
                error_name: "",
                error_fields: "",
            };
            let encoded = metadata.encode().unwrap();
            assert_eq!(Metadata::decode(&encoded), Some(metadata));
            if depth > 2 {
                for old_version in [3, 4, 5] {
                    let mut legacy = encoded.clone();
                    legacy[0] = old_version;
                    assert!(Metadata::decode(&legacy).is_none());
                }
            }
        }
        let too_deep = Metadata {
            family: Family::NestedOption,
            success,
            payload_offset: width as u8,
            inner_offset: (MAX_NESTED_OPTION_DEPTH * width) as u8,
            size: (MAX_NESTED_OPTION_DEPTH + 2) * width,
            error_id: 0,
            error_name: "",
            error_fields: "",
        };
        assert!(too_deep.encode().is_none());
    }

    #[test]
    fn version_two_metadata_remains_decodable() {
        let metadata = Metadata {
            family: Family::Option,
            success: Scalar::I32,
            payload_offset: 4,
            inner_offset: 0,
            size: 8,
            error_id: 0,
            error_name: "",
            error_fields: "",
        };
        let mut encoded = metadata.encode().unwrap();
        encoded[0] = 2;
        assert_eq!(Metadata::decode(&encoded), Some(metadata));
    }

    #[test]
    fn unit_result_metadata_is_version_four_only() {
        let metadata = Metadata {
            family: Family::Result,
            success: Scalar::Unit,
            payload_offset: 4,
            inner_offset: 0,
            size: 12,
            error_id: 9,
            error_name: "Error",
            error_fields: "",
        };
        let encoded = metadata.encode().unwrap();
        assert_eq!(encoded[0], VERSION);
        assert_eq!(Metadata::decode(&encoded), Some(metadata));
        for old_version in [2, 3] {
            let mut old = encoded.clone();
            old[0] = old_version;
            assert!(Metadata::decode(&old).is_none());
        }
        let mut v4 = encoded.clone();
        v4[0] = 4;
        assert_eq!(
            Metadata::decode(&v4),
            Some(Metadata {
                error_fields: "",
                ..metadata
            })
        );
        assert!(Metadata {
            family: Family::OptionalResult,
            ..metadata
        }
        .encode()
        .is_none());
        assert!(Metadata {
            payload_offset: 8,
            ..metadata
        }
        .encode()
        .is_none());
    }

    #[test]
    fn error_outcome_metadata_still_requires_error_identity_and_name() {
        for family in [Family::Result, Family::OptionalResult] {
            let metadata = Metadata {
                family,
                success: Scalar::I32,
                payload_offset: 4,
                inner_offset: if family == Family::OptionalResult {
                    4
                } else {
                    0
                },
                size: 12,
                error_id: 1,
                error_name: "Error",
                error_fields: "",
            };
            let encoded = metadata.encode().unwrap();
            assert_eq!(Metadata::decode(&encoded), Some(metadata));
            assert!(Metadata {
                error_id: 0,
                ..metadata
            }
            .encode()
            .is_none());
            assert!(Metadata {
                error_name: "",
                error_fields: "",
                ..metadata
            }
            .encode()
            .is_none());
            assert!(Metadata::decode(&encoded[..HEADER_BYTES]).is_none());
        }
    }

    #[test]
    fn derived_error_field_schema_round_trips_and_rejects_bad_offsets() {
        let metadata = Metadata {
            family: Family::Result,
            success: Scalar::I32,
            payload_offset: 8,
            inner_offset: 0,
            size: 32,
            error_id: 19,
            error_name: "pkg::module::Derived",
            error_fields: "code,8,4,0;stage,3,8,4;observed,5,16,8",
        };
        let encoded = metadata.encode().unwrap();
        assert_eq!(encoded[0], VERSION);
        assert_eq!(Metadata::decode(&encoded), Some(metadata));
        assert_eq!(
            parse_error_fields(metadata.error_fields).unwrap(),
            [
                ErrorField {
                    name: "code",
                    scalar: Scalar::U32,
                    source_offset: 4,
                    canonical_offset: 0,
                },
                ErrorField {
                    name: "stage",
                    scalar: Scalar::I16,
                    source_offset: 8,
                    canonical_offset: 4,
                },
                ErrorField {
                    name: "observed",
                    scalar: Scalar::I64,
                    source_offset: 16,
                    canonical_offset: 8,
                },
            ]
        );
        assert!(Metadata {
            error_fields: "code,8,4,0;stage,3,8,8;observed,5,16,4",
            ..metadata
        }
        .encode()
        .is_none());
        assert!(Metadata {
            error_fields: "stage,3,8,0",
            ..metadata
        }
        .encode()
        .is_none());
        assert!(Metadata {
            error_fields: "code,8,28,0",
            ..metadata
        }
        .encode()
        .is_none());

        let string_metadata = Metadata {
            error_fields: "code,8,4,0;message,14,8,4",
            ..metadata
        };
        assert_eq!(
            Metadata::decode(&string_metadata.encode().unwrap()),
            Some(string_metadata)
        );
        assert!(Metadata {
            error_fields: "code,8,4,0;message,14,8,2",
            ..string_metadata
        }
        .encode()
        .is_none());

        let nested_metadata = Metadata {
            error_fields: "code,8,4,0;detail.message,14,8,4;detail.count,3,20,12",
            size: 32,
            ..metadata
        };
        assert_eq!(
            Metadata::decode(&nested_metadata.encode().unwrap()),
            Some(nested_metadata)
        );
        let array_metadata = Metadata {
            error_fields: "code,8,4,0;items.0.label,14,8,4;items.0.count,7,20,12;items.1.label,14,24,16;items.1.count,7,36,24",
            size: 48,
            ..metadata
        };
        let encoded_array = array_metadata.encode().unwrap();
        assert_eq!(Metadata::decode(&encoded_array), Some(array_metadata));
        let mut legacy_array = encoded_array;
        legacy_array[0] = 6;
        assert!(Metadata::decode(&legacy_array).is_none());
        let list_metadata = Metadata {
            error_fields: "code,8,4,0;values,23,8,4",
            size: 32,
            ..metadata
        };
        let encoded_list = list_metadata.encode().unwrap();
        assert_eq!(Metadata::decode(&encoded_list), Some(list_metadata));
        let mut legacy_list = encoded_list;
        legacy_list[0] = 7;
        assert!(Metadata::decode(&legacy_list).is_none());
        let string_list_metadata = Metadata {
            error_fields: "code,8,4,0;values,27,8,4",
            size: 32,
            ..metadata
        };
        let mut legacy_string_list = string_list_metadata.encode().unwrap();
        legacy_string_list[0] = 8;
        assert!(Metadata::decode(&legacy_string_list).is_none());
        for list_scalar in [
            Scalar::ListBool,
            Scalar::ListChar,
            Scalar::ListI8,
            Scalar::ListI16,
            Scalar::ListI32,
            Scalar::ListI64,
            Scalar::ListU8,
            Scalar::ListU16,
            Scalar::ListU32,
            Scalar::ListU64,
            Scalar::ListF32,
            Scalar::ListF64,
            Scalar::ListString,
        ] {
            let schema = format!("code,8,4,0;values,{},8,4", list_scalar as u8);
            let encoded = Metadata {
                error_fields: &schema,
                ..list_metadata
            }
            .encode()
            .unwrap();
            assert_eq!(Metadata::decode(&encoded).unwrap().error_fields, schema);
            assert_eq!(
                list_scalar.list_element().unwrap().as_list(),
                Some(list_scalar)
            );
        }
        assert!(Metadata {
            success: Scalar::ListU32,
            ..list_metadata
        }
        .encode()
        .is_none());
        for invalid_path in [".message", "detail.", "detail..message"] {
            assert!(Metadata {
                error_fields: match invalid_path {
                    ".message" => "code,8,4,0;.message,14,8,4",
                    "detail." => "code,8,4,0;detail.,14,8,4",
                    _ => "code,8,4,0;detail..message,14,8,4",
                },
                ..nested_metadata
            }
            .encode()
            .is_none());
        }
    }

    #[test]
    fn library_metadata_is_versioned_and_bound_to_exact_unique_aliases() {
        let outcome = Metadata {
            family: Family::Result,
            success: Scalar::I32,
            payload_offset: 4,
            inner_offset: 0,
            size: 12,
            error_id: 7,
            error_name: "Error",
            error_fields: "",
        };
        let records = [
            LibraryMetadata {
                alias: "pkg::first",
                outcome,
            },
            LibraryMetadata {
                alias: "renamed",
                outcome: Metadata {
                    family: Family::Option,
                    success: Scalar::Bool,
                    payload_offset: 1,
                    inner_offset: 0,
                    size: 2,
                    error_id: 0,
                    error_name: "",
                    error_fields: "",
                },
            },
        ];
        let bytes = LibraryMetadata::encode_all(&records).unwrap();
        assert_eq!(bytes[0], LIBRARY_VERSION);
        assert_eq!(LibraryMetadata::decode_all(&bytes), Some(records.to_vec()));
        assert!(LibraryMetadata::encode_all(&[records[0], records[0]]).is_none());
        let mut bad_version = bytes.clone();
        bad_version[0] = LIBRARY_VERSION + 1;
        assert!(LibraryMetadata::decode_all(&bad_version).is_none());
        let mut trailing = bytes;
        trailing.push(0);
        assert!(LibraryMetadata::decode_all(&trailing).is_none());
    }
}
