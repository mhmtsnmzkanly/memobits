use crate::error_fields::valid_error_fields;
use crate::{
    Family, Scalar, ERROR_ID_BYTES, HEADER_BYTES, LIBRARY_VERSION, MAX_NAME_BYTES,
    MAX_NESTED_OPTION_DEPTH, VERSION,
};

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
            let max_depth = if version >= 12 {
                MAX_NESTED_OPTION_DEPTH
            } else {
                16
            };
            return width != 0
                && u32::from(self.payload_offset) == width
                && nested_payload_offset >= width
                && nested_payload_offset.is_multiple_of(width)
                && (2..=max_depth).contains(&depth)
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
                    version >= 10,
                    version >= 11,
                    version >= 12,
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
                version >= 10,
                version >= 11,
                version >= 12,
            )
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
