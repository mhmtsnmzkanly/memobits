//! Source-level host declarations. Engine bindings and I/O live outside Core.
pub const CONSOLE_MODULE: &str = "memobits:console";

#[derive(Hash, Debug, Clone, Copy, PartialEq, Eq)]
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

/// Sized buffer templates are installed separately with an inferred const length.
pub fn console_api(alloc: bool) -> impl Iterator<Item = &'static Signature> {
    CONSOLE.iter().filter(move |s| {
        !s.operation.is_buffer_io() && s.operation != Granted && (alloc || s.operation != ReadLine)
    })
}

/// A service's source namespace and the logical imports used before ABI adaptation.
pub struct Provider {
    pub path: &'static str,
    pub capability: &'static str,
    pub module: &'static str,
    operations: &'static [(&'static str, &'static [HostValueType], HostValueType)],
}

pub const ARGS_MODULE: &str = "memobits:args";
pub const ENV_MODULE: &str = "memobits:env";
pub const READ_MODULE: &str = "memobits:fs_read";
pub const WRITE_MODULE: &str = "memobits:fs_write";
pub const WALL_MODULE: &str = "memobits:wall";
pub const MONOTONIC_MODULE: &str = "memobits:monotonic";
pub const RANDOM_MODULE: &str = "memobits:random";
pub const CUSTOM_MODULE: &str = "memobits:custom";
pub const HTTP_MODULE: &str = "memobits:http";
pub const PROVIDERS: &[Provider] = &[
    Provider {
        path: "host::http",
        capability: "http",
        module: HTTP_MODULE,
        operations: &[
            ("start", &[U32], U32),
            ("poll", &[U32], U32),
            ("body", &[U32], OptionString),
            ("close", &[U32], U32),
        ],
    },
    Provider {
        path: "host::custom",
        capability: "custom",
        module: CUSTOM_MODULE,
        operations: &[],
    },
    Provider {
        path: "host::wall",
        capability: "wall",
        module: WALL_MODULE,
        operations: &[("unix_ms", &[], I64)],
    },
    Provider {
        path: "host::monotonic",
        capability: "monotonic",
        module: MONOTONIC_MODULE,
        operations: &[("elapsed_ns", &[], I64)],
    },
    Provider {
        path: "host::random",
        capability: "random",
        module: RANDOM_MODULE,
        operations: &[("next_u32", &[], U32)],
    },
    Provider {
        path: CONSOLE_PATH,
        capability: "console",
        module: CONSOLE_MODULE,
        operations: &[],
    },
    Provider {
        path: "host::fs_read",
        capability: "fs_read",
        module: READ_MODULE,
        operations: &[("get", &[String], OptionString)],
    },
    Provider {
        path: "host::fs_write",
        capability: "fs_write",
        module: WRITE_MODULE,
        operations: &[
            ("create", &[String, String], U32),
            ("delete", &[String], U32),
            ("move", &[String, String], U32),
            ("rename", &[String, String], U32),
        ],
    },
    Provider {
        path: "host::args",
        capability: "args",
        module: ARGS_MODULE,
        operations: &[("count", &[], U32), ("get", &[U32], OptionString)],
    },
    Provider {
        path: "host::env",
        capability: "env",
        module: ENV_MODULE,
        operations: &[("get", &[String], OptionString)],
    },
];

impl Provider {
    pub fn api(
        &self,
        alloc: bool,
    ) -> impl Iterator<Item = (&str, &[HostValueType], HostValueType)> + '_ {
        console_api(alloc)
            .filter(|_| self.module == CONSOLE_MODULE)
            .map(|sig| (sig.name, sig.params, sig.result))
            .chain(
                self.operations
                    .iter()
                    .copied()
                    .filter(move |(_, _, ty)| alloc || *ty != OptionString),
            )
    }
}

pub fn provider(path: &str) -> Option<&'static Provider> {
    PROVIDERS.iter().find(|p| p.path == path)
}

pub fn provider_path(path: &str) -> Option<(&'static Provider, &str)> {
    PROVIDERS.iter().find_map(|p| {
        let suffix = path.strip_prefix(p.path)?;
        Some((
            p,
            if suffix.is_empty() {
                ""
            } else {
                suffix.strip_prefix("::")?
            },
        ))
    })
}

/// Source-facing CLI modules. Physical imports keep independent grant checks.
pub const CLI_MODULES: &[&str] = &[
    "host::cli::io",
    "host::cli::time",
    "host::cli::fs",
    "host::cli::http",
    "host::cli::args",
    "host::cli::env",
    "host::cli::custom",
    "host::cli::random",
];

pub fn cli_module(path: &str) -> Option<(&'static str, &str)> {
    CLI_MODULES.iter().find_map(|&name| {
        let suffix = path.strip_prefix(name)?;
        Some((
            name,
            if suffix.is_empty() {
                ""
            } else {
                suffix.strip_prefix("::")?
            },
        ))
    })
}

impl Provider {
    pub fn cli_module(&self) -> &'static str {
        match self.capability {
            "console" => "host::cli::io",
            "fs_read" | "fs_write" => "host::cli::fs",
            "wall" | "monotonic" => "host::cli::time",
            "args" => "host::cli::args",
            "env" => "host::cli::env",
            "random" => "host::cli::random",
            "custom" => "host::cli::custom",
            "http" => "host::cli::http",
            _ => unreachable!("unknown CLI service"),
        }
    }
}

pub fn cli_io_helpers(optional: bool) -> &'static str {
    if optional {
        r#"
pub fn write_owned(value: string) -> () ! Permission { write_str(value.borrow()) }
pub fn writeln(value: borrow string) -> () ! Permission {
    try write_str(value) else err { return Err(err); };
    write_str("\n")
}
pub fn println(value: borrow string) -> () ! Permission { writeln(value) }
"#
    } else {
        r#"
pub fn write_owned(value: string) { write_str(value.borrow()); }
pub fn writeln(value: borrow string) { write_str(value); write_str("\n"); }
pub fn println(value: borrow string) { writeln(value); }
"#
    }
}
