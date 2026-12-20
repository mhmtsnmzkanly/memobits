//! Source-level host declarations. Engine bindings and I/O live outside Core.
pub const CONSOLE_MODULE: &str = "memobits:console";

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[cfg_attr(
    feature = "serde",
    derive(serde::Deserialize),
    serde(rename_all = "lowercase")
)]
pub enum HostValueType {
    I32,
    U32,
    I64,
    F32,
    F64,
    String,
    /// An optional `string` (`string?`).
    #[cfg_attr(feature = "serde", serde(rename = "string?"))]
    OptionString,
    /// A fixed byte buffer, shared for input or borrowed for output; `N` comes from the
    /// guest declaration and is passed to the host as the byte length.
    Bytes,
    Unit,
}

/// A `memobits:console` capability the backend knows how to adapt.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ConsoleImport {
    WriteI32,
    ReadScalar,
    Granted,
    WriteScalar,
    WriteStr,
    WriteError,
    WriteByte,
    WriteBytes,
    Flush,
    IsTerminal,
    ReadInto,
    ReadLineInto,
    ReadLine,
}

impl ConsoleImport {
    pub fn from_name(name: &str) -> Option<Self> {
        CONSOLE.iter().find(|s| s.name == name).map(|s| s.operation)
    }

    pub fn is_buffer_io(self) -> bool {
        self.is_sized_read() || self == Self::WriteBytes
    }

    pub fn is_text_output(self) -> bool {
        matches!(self, Self::WriteStr | Self::WriteError)
    }

    pub fn is_sized_read(self) -> bool {
        matches!(self, Self::ReadInto | Self::ReadLineInto)
    }
}

pub struct Signature {
    pub operation: ConsoleImport,
    pub name: &'static str,
    pub params: &'static [HostValueType],
    pub result: HostValueType,
}

const fn signature(
    operation: ConsoleImport,
    name: &'static str,
    params: &'static [HostValueType],
    result: HostValueType,
) -> Signature {
    Signature {
        operation,
        name,
        params,
        result,
    }
}

use ConsoleImport::*;
use HostValueType::*;

/// The two physical read_line imports are private to the Wasm adapter.
pub const CONSOLE: &[Signature] = &[
    signature(WriteI32, "write_i32", &[I32], Unit),
    signature(ReadScalar, "read_scalar", &[], U32),
    signature(Granted, "console_granted", &[], U32),
    signature(WriteScalar, "write_scalar", &[U32], Unit),
    signature(WriteStr, "write_str", &[String], Unit),
    signature(WriteError, "write_error", &[String], Unit),
    signature(WriteByte, "write_byte", &[U32], Unit),
    signature(WriteBytes, "write_bytes", &[Bytes], U32),
    signature(Flush, "flush", &[U32], Unit),
    signature(IsTerminal, "is_terminal", &[U32], U32),
    signature(ReadLine, "read_line", &[], OptionString),
    signature(ReadInto, "read_into", &[Bytes], U32),
    signature(ReadLineInto, "read_line_into", &[Bytes], I32),
];

/// Source namespace, distinct from the Wasm import module.
pub const CONSOLE_PATH: &str = "host::console";

/// Sized buffers still take their concrete array length from an extern declaration.
pub fn console_api(alloc: bool) -> impl Iterator<Item = &'static Signature> {
    CONSOLE.iter().filter(move |s| {
        !s.operation.is_buffer_io() && s.operation != Granted && (alloc || s.operation != ReadLine)
    })
}
