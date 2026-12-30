//! Checked-trap reporting: reason codes, the source location table and its
//! Wasm custom section.
//!
//! Protocol (see `docs/compiler/architecture.md`, "Trap reporting"): before a checked operation
//! traps, generated code stores `(location_id << 8) | reason_code` into the
//! exported global `__mb_trap` and executes `unreachable`. Native division
//! sites store their code before dividing and let Wasm trap by itself. The
//! location id indexes the `memobits.traps` custom section, a plain-text table
//! mapping ids to source positions, so an artifact is self-describing.

/// Export name of the trap record global (the value of
/// `memobits_wasm::TRAP_EXPORT`; the runtime does not depend on the backend).
pub(crate) const TRAP_EXPORT: &str = "__mb_trap";

/// Name of the custom section holding the location table (the value of
/// `memobits_wasm::TRAP_SECTION`).
pub const TRAP_SECTION: &str = "memobits.traps";

const TABLE_HEADER: &str = "memobits-traps 1";

/// Why a checked operation failed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TrapReason {
    AddOverflow,
    SubtractOverflow,
    MultiplyOverflow,
    NegateOverflow,
    DivisionByZero,
    RemainderByZero,
    DivisionOverflow,
    IndexOutOfBounds,
    ArgumentRange,
    HeapAllocation,
    ShiftCount,
    AssertionFailed,
    InvalidFunction,
}

impl TrapReason {
    /// The reason for an explicit (`unreachable`) trap code; the native
    /// division codes 5 and 6 are not explicit and yield `None`.
    pub fn from_explicit_code(code: u8) -> Option<Self> {
        Some(match code {
            1 => Self::AddOverflow,
            2 => Self::SubtractOverflow,
            3 => Self::MultiplyOverflow,
            4 => Self::NegateOverflow,
            7 => Self::DivisionOverflow,
            8 => Self::IndexOutOfBounds,
            9 => Self::ArgumentRange,
            10 => Self::HeapAllocation,
            11 => Self::ShiftCount,
            12 => Self::AssertionFailed,
            13 => Self::InvalidFunction,
            _ => return None,
        })
    }

    /// The user-facing description.
    pub fn message(self) -> &'static str {
        match self {
            Self::AddOverflow => "integer overflow in addition",
            Self::SubtractOverflow => "integer overflow in subtraction",
            Self::MultiplyOverflow => "integer overflow in multiplication",
            Self::NegateOverflow => "integer overflow in negation",
            Self::DivisionByZero => "division by zero",
            Self::RemainderByZero => "remainder by zero",
            Self::DivisionOverflow => "integer overflow in division",
            Self::IndexOutOfBounds => "array index out of bounds",
            Self::ArgumentRange => "argument out of range for its parameter type",
            Self::HeapAllocation => "guest heap allocation failed",
            Self::ShiftCount => "shift count must be less than the bit width",
            Self::AssertionFailed => "assertion failed",
            Self::InvalidFunction => "call through an invalid function value",
        }
    }
}

/// A resolved source position with the text of its line, so a report needs no
/// access to the source files.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SourceLocation {
    pub file: String,
    /// 1-based.
    pub line: u32,
    /// 1-based, counting Unicode scalars.
    pub column: u32,
    /// Caret width in scalars (at least 1).
    pub width: u32,
    /// The source line without its terminator.
    pub text: String,
}

/// Location ids (1-based, in order) to source positions.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct TrapTable {
    pub locations: Vec<SourceLocation>,
}

impl TrapTable {
    /// The custom section payload.
    pub fn encode(&self) -> Vec<u8> {
        use std::fmt::Write;
        fn field(text: &mut String, value: &str) {
            let mut start = 0;
            for (i, _) in value.match_indices(['\t', '\n', '\r']) {
                text.push_str(&value[start..i]);
                text.push(' ');
                start = i + 1;
            }
            text.push_str(&value[start..]);
        }
        let mut text = String::from(TABLE_HEADER);
        text.push('\n');
        for location in &self.locations {
            field(&mut text, &location.file);
            write!(
                &mut text,
                "\t{}\t{}\t{}\t",
                location.line, location.column, location.width
            )
            .unwrap();
            field(&mut text, &location.text);
            text.push('\n');
        }
        text.into_bytes()
    }

    fn records(payload: &[u8]) -> Option<std::str::Lines<'_>> {
        let mut lines = std::str::from_utf8(payload).ok()?.lines();
        (lines.next()? == TABLE_HEADER).then_some(lines)
    }

    fn record(line: &str) -> Option<SourceLocation> {
        let mut fields = line.splitn(5, '\t');
        let file = fields.next()?;
        let line = fields.next()?.parse().ok()?;
        let column = fields.next()?.parse().ok()?;
        let width = fields.next()?.parse().ok()?;
        let text = fields.next()?;
        Some(SourceLocation {
            file: file.to_owned(),
            line,
            column,
            width,
            text: text.to_owned(),
        })
    }

    /// A missing or invalid table means a generic trap. A valid table
    /// with a missing slot still identifies the checked trap reason.
    pub(crate) fn lookup(payload: &[u8], id: u32) -> Option<Option<SourceLocation>> {
        let mut records = Self::records(payload)?;
        Some(
            id.checked_sub(1)
                .and_then(|index| records.nth(index as usize))
                .and_then(Self::record)
                .filter(|location| location.line != 0),
        )
    }

    /// Parse a payload; `None` when it is not a table of this format.
    pub fn decode(payload: &[u8]) -> Option<Self> {
        let locations = Self::records(payload)?
            .map(|line| {
                Self::record(line).unwrap_or_else(|| SourceLocation {
                    file: String::new(),
                    line: 0,
                    column: 0,
                    width: 1,
                    text: String::new(),
                })
            })
            .collect();
        Some(Self { locations })
    }

    /// The location for a 1-based id; unreadable (blank) records are `None`.
    pub fn get(&self, id: u32) -> Option<&SourceLocation> {
        let index = usize::try_from(id).ok()?.checked_sub(1)?;
        self.locations
            .get(index)
            .filter(|location| location.line != 0)
    }
}

/// Append a custom section to a Wasm module.
pub fn with_custom_section(module: &[u8], name: &str, payload: &[u8]) -> Vec<u8> {
    fn leb_size(value: u32) -> usize {
        (u32::BITS - value.leading_zeros()).max(1).div_ceil(7) as usize
    }
    let body = leb_size(name.len() as u32) + name.len() + payload.len();
    let mut out = Vec::with_capacity(module.len() + 1 + leb_size(body as u32) + body);
    out.extend_from_slice(module);
    out.push(0);
    write_leb(&mut out, body as u32);
    write_leb(&mut out, name.len() as u32);
    out.extend_from_slice(name.as_bytes());
    out.extend_from_slice(payload);
    out
}

/// The module without any custom section called `name`. A module whose
/// section framing is unreadable is returned unchanged.
pub fn without_custom_section(module: &[u8], name: &str) -> Vec<u8> {
    let Some(header) = module.get(..8) else {
        return module.to_vec();
    };
    let mut out = header.to_vec();
    let mut rest = &module[8..];
    while let Some((&id, tail)) = rest.split_first() {
        let Some((size, after)) = read_leb(tail) else {
            return module.to_vec();
        };
        let Some((payload, remaining)) = after.split_at_checked(size as usize) else {
            return module.to_vec();
        };
        let drop = id == 0
            && read_leb(payload)
                .is_some_and(|(len, data)| data.get(..len as usize) == Some(name.as_bytes()));
        if !drop {
            out.extend_from_slice(&rest[..rest.len() - remaining.len()]);
        }
        rest = remaining;
    }
    out
}

/// Append `table` to a module as the `memobits.traps` section.
pub fn with_trap_table(module: &[u8], table: &TrapTable) -> Vec<u8> {
    with_custom_section(module, TRAP_SECTION, &table.encode())
}

/// The payload of the first custom section called `name`, if the module's
/// section framing is readable up to it.
pub fn custom_section<'a>(module: &'a [u8], name: &str) -> Option<&'a [u8]> {
    custom_sections(module, name).next()
}

/// Scan matching sections without copying arbitrary section contents.
pub(crate) fn custom_sections<'a, 'n>(
    module: &'a [u8],
    name: &'n str,
) -> impl Iterator<Item = &'a [u8]> + 'n
where
    'a: 'n,
{
    let mut rest = module.get(8..).unwrap_or_default();
    std::iter::from_fn(move || {
        while let Some((&id, tail)) = rest.split_first() {
            let (size, tail) = read_leb(tail)?;
            let (payload, remaining) = tail.split_at_checked(size as usize)?;
            rest = remaining;
            if id == 0 {
                let (name_len, after) = read_leb(payload)?;
                let (section_name, data) = after.split_at_checked(name_len as usize)?;
                if section_name == name.as_bytes() {
                    return Some(data);
                }
            }
        }
        None
    })
}

fn write_leb(out: &mut Vec<u8>, mut value: u32) {
    loop {
        let byte = (value & 0x7f) as u8;
        value >>= 7;
        if value == 0 {
            out.push(byte);
            return;
        }
        out.push(byte | 0x80);
    }
}

fn read_leb(bytes: &[u8]) -> Option<(u32, &[u8])> {
    let mut value = 0u32;
    for (index, &byte) in bytes.iter().enumerate().take(5) {
        if index == 4 && byte > 0x0f {
            return None;
        }
        value |= u32::from(byte & 0x7f) << (7 * index);
        if byte & 0x80 == 0 {
            return Some((value, &bytes[index + 1..]));
        }
    }
    None
}

#[test]
fn indexed_locations_match_full_decode_even_after_unreadable_records() {
    let mut payload = b"memobits-traps 1\r\nbad\nfile\t0\t2\t3\ttext\n".to_vec();
    payload.extend_from_slice("a.mb\t7\t2\t1\tβ\tend\r\n".as_bytes());
    let full = TrapTable::decode(&payload).unwrap();
    for id in [0, 1, 2, 3, 4, u32::MAX] {
        assert_eq!(TrapTable::lookup(&payload, id), Some(full.get(id).cloned()));
    }
    assert_eq!(TrapTable::lookup(b"wrong", 1), None);
    payload.push(255);
    assert_eq!(TrapTable::lookup(&payload, 3), None);
}

#[test]
fn encoding_sanitizes_each_separator_and_preserves_leb_boundaries() {
    let table = TrapTable {
        locations: vec![SourceLocation {
            file: "α\tb".into(),
            line: 7,
            column: 2,
            width: 1,
            text: "a\r\nb\t".into(),
        }],
    };
    assert_eq!(
        table.encode(),
        "memobits-traps 1\nα b\t7\t2\t1\ta  b \n".as_bytes()
    );
    let base = b"\0asm\x01\0\0\0";
    for n in [0, 1, 125, 126, 127, 128, 16383, 16384] {
        let name = "x".repeat(n);
        let payload = vec![42; n];
        let bytes = with_custom_section(base, &name, &payload);
        assert_eq!(custom_section(&bytes, &name), Some(payload.as_slice()));
        assert_eq!(without_custom_section(&bytes, &name), base);
    }
}
