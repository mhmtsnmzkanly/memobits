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
/// entry family while continuing to decode version 2 metadata.
const VERSION: u8 = 3;
const PREVIOUS_VERSION: u8 = 2;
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
    NestedI32Option,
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
            _ => return None,
        })
    }

    pub fn width(self) -> u32 {
        match self {
            Self::Bool | Self::I8 | Self::U8 => 1,
            Self::I16 | Self::U16 => 2,
            Self::I32 | Self::U32 | Self::F32 | Self::Char => 4,
            Self::I64 | Self::U64 | Self::F64 => 8,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Metadata<'a> {
    pub family: Family,
    pub success: Scalar,
    pub payload_offset: u8,
    /// Offset of the inner payload for `OptionalResult` or `NestedI32Option`;
    /// zero otherwise.
    pub inner_offset: u8,
    pub size: u32,
    pub error_id: u32,
    pub error_name: &'a str,
}

impl<'a> Metadata<'a> {
    pub fn encode(self) -> Option<Vec<u8>> {
        if !self.valid() {
            return None;
        }
        let family = match self.family {
            Family::Result => 1,
            Family::OptionalResult => 2,
            Family::Option => 3,
            Family::NestedI32Option => 4,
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
        Some(bytes)
    }

    pub fn decode(bytes: &'a [u8]) -> Option<Self> {
        if !(HEADER_BYTES..=HEADER_BYTES + MAX_NAME_BYTES).contains(&bytes.len()) {
            return None;
        }
        let [version, family, scalar, payload_offset, inner_offset] = bytes[..5] else {
            return None;
        };
        if !matches!(version, VERSION | PREVIOUS_VERSION) {
            return None;
        }
        let metadata = Self {
            family: match family {
                1 => Family::Result,
                2 => Family::OptionalResult,
                3 => Family::Option,
                4 if version == VERSION => Family::NestedI32Option,
                _ => return None,
            },
            success: Scalar::from_tag(scalar)?,
            payload_offset,
            inner_offset,
            size: u32::from_le_bytes(bytes[5..9].try_into().ok()?),
            error_id: u32::from_le_bytes(bytes[9..13].try_into().ok()?),
            error_name: std::str::from_utf8(&bytes[HEADER_BYTES..]).ok()?,
        };
        metadata.valid().then_some(metadata)
    }

    fn valid(self) -> bool {
        let offset = u32::from(self.payload_offset);
        if self.family == Family::NestedI32Option {
            return self.success == Scalar::I32
                && self.payload_offset == 4
                && self.inner_offset == 4
                && self.size == 12
                && self.error_id == 0
                && self.error_name.is_empty();
        }
        if self.family == Family::Option {
            return offset == self.success.width()
                && self.inner_offset == 0
                && self.size >= offset + self.success.width()
                && self.size.is_multiple_of(offset)
                && self.error_id == 0
                && self.error_name.is_empty();
        }
        matches!(offset, 4 | 8)
            && offset >= self.success.width()
            && match self.family {
                Family::Result => self.inner_offset == 0,
                Family::OptionalResult => {
                    u32::from(self.inner_offset) == self.success.width()
                        && self.size >= offset + u32::from(self.inner_offset) + self.success.width()
                }
                Family::Option | Family::NestedI32Option => unreachable!("handled above"),
            }
            && self.size >= offset + ERROR_ID_BYTES + 4
            && self.size.is_multiple_of(offset)
            && self.error_id != 0
            && (1..=MAX_NAME_BYTES).contains(&self.error_name.len())
            && !self
                .error_name
                .chars()
                .any(|ch| ch.is_control() || matches!(ch, '\u{2028}' | '\u{2029}'))
    }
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
            if item.outcome.family == Family::NestedI32Option
                || (item.outcome.family != Family::Option && item.outcome.error_name != "Error")
            {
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
            if outcome.family == Family::NestedI32Option
                || (outcome.family != Family::Option && outcome.error_name != "Error")
            {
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
    fn nested_i32_option_metadata_round_trips_only_the_supported_layout() {
        let metadata = Metadata {
            family: Family::NestedI32Option,
            success: Scalar::I32,
            payload_offset: 4,
            inner_offset: 4,
            size: 12,
            error_id: 0,
            error_name: "",
        };
        let encoded = metadata.encode().unwrap();
        assert_eq!(encoded[0], VERSION);
        assert_eq!(Metadata::decode(&encoded), Some(metadata));
        for invalid in [
            Metadata {
                success: Scalar::I64,
                ..metadata
            },
            Metadata {
                payload_offset: 8,
                ..metadata
            },
            Metadata {
                inner_offset: 8,
                ..metadata
            },
            Metadata {
                size: 16,
                ..metadata
            },
            Metadata {
                error_id: 1,
                ..metadata
            },
        ] {
            assert!(invalid.encode().is_none());
        }
        let mut invalid_version = encoded;
        invalid_version[0] = PREVIOUS_VERSION;
        assert!(Metadata::decode(&invalid_version).is_none());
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
        };
        let mut encoded = metadata.encode().unwrap();
        encoded[0] = PREVIOUS_VERSION;
        assert_eq!(Metadata::decode(&encoded), Some(metadata));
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
                ..metadata
            }
            .encode()
            .is_none());
            assert!(Metadata::decode(&encoded[..HEADER_BYTES]).is_none());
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
