//! Versioned, typed Component imports shared by the compiler and runtime.
pub const CONTRACT: &str = include_str!("../wit/host.wit");

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ValueType {
    S32,
    U32,
    S64,
    Text,
    Bytes,
    Line,
}
use ValueType::*;

#[derive(Debug)]
pub struct Operation {
    pub module: &'static str,
    pub name: &'static str,
    pub interface: &'static str,
    pub member: &'static str,
    pub param: Option<ValueType>,
    pub result: Option<ValueType>,
}

macro_rules! operation {
    ($service:literal,$interface:literal,$name:literal,$member:literal,$param:expr,$result:expr) => {
        Operation {
            module: concat!("memobits:", $service),
            name: $name,
            interface: concat!("memobits:host/", $interface, "@1.0.0"),
            member: $member,
            param: $param,
            result: $result,
        }
    };
}

pub const OPERATIONS: &[Operation] = &[
    operation!(
        "console",
        "console",
        "write_i32",
        "write-i32",
        Some(S32),
        None
    ),
    operation!(
        "console",
        "console",
        "read_scalar",
        "read-scalar",
        None,
        Some(U32)
    ),
    operation!(
        "console",
        "console",
        "write_scalar",
        "write-scalar",
        Some(U32),
        None
    ),
    operation!(
        "console",
        "console",
        "console_granted",
        "console-granted",
        None,
        Some(U32)
    ),
    operation!(
        "console",
        "console",
        "write_byte",
        "write-byte",
        Some(U32),
        None
    ),
    operation!("console", "console", "flush", "flush", Some(U32), None),
    operation!(
        "console",
        "console",
        "is_terminal",
        "is-terminal",
        Some(U32),
        Some(U32)
    ),
    operation!("args", "args", "count", "count", None, Some(U32)),
    operation!("args", "args", "granted", "granted", None, Some(U32)),
    operation!("wall", "wall", "unix_ms", "unix-ms", None, Some(S64)),
    operation!("wall", "wall", "granted", "granted", None, Some(U32)),
    operation!(
        "monotonic",
        "monotonic",
        "elapsed_ns",
        "elapsed-ns",
        None,
        Some(S64)
    ),
    operation!(
        "monotonic",
        "monotonic",
        "granted",
        "granted",
        None,
        Some(U32)
    ),
    operation!("random", "random", "next_u32", "next-u32", None, Some(U32)),
    operation!("random", "random", "granted", "granted", None, Some(U32)),
    operation!("env", "env", "granted", "granted", None, Some(U32)),
    operation!("fs_read", "fs-read", "granted", "granted", None, Some(U32)),
    operation!(
        "fs_write",
        "fs-write",
        "granted",
        "granted",
        None,
        Some(U32)
    ),
    operation!("http", "http", "start", "start", Some(U32), Some(U32)),
    operation!("http", "http", "poll", "poll", Some(U32), Some(U32)),
    operation!("http", "http", "close", "close", Some(U32), Some(U32)),
    operation!("http", "http", "granted", "granted", None, Some(U32)),
    operation!(
        "console",
        "console",
        "write_str",
        "write-str",
        Some(Text),
        None
    ),
    operation!(
        "console",
        "console",
        "write_error",
        "write-error",
        Some(Text),
        None
    ),
    operation!(
        "console",
        "console",
        "write_bytes",
        "write-bytes",
        Some(Bytes),
        Some(U32)
    ),
    operation!(
        "console",
        "console",
        "read_into",
        "read-into",
        Some(U32),
        Some(Bytes)
    ),
    operation!(
        "console",
        "console",
        "read_line_into",
        "read-line-into",
        Some(U32),
        Some(Line)
    ),
    operation!(
        "console",
        "console",
        "read_line_len",
        "read-line-len",
        None,
        Some(S32)
    ),
    operation!(
        "console",
        "console",
        "read_line_copy",
        "read-line-copy",
        None,
        Some(Text)
    ),
    operation!("args", "args", "get_len", "get-len", Some(U32), Some(S32)),
    operation!(
        "args",
        "args",
        "get_copy",
        "get-copy",
        Some(U32),
        Some(Text)
    ),
    operation!("env", "env", "get_len", "get-len", Some(Text), Some(S32)),
    operation!("env", "env", "get_copy", "get-copy", Some(Text), Some(Text)),
    operation!(
        "fs_read",
        "fs-read",
        "get_len",
        "get-len",
        Some(Text),
        Some(S32)
    ),
    operation!(
        "fs_read",
        "fs-read",
        "get_copy",
        "get-copy",
        Some(Text),
        Some(Text)
    ),
    operation!(
        "fs_write",
        "fs-write",
        "create",
        "create",
        Some(Text),
        Some(U32)
    ),
    operation!(
        "fs_write",
        "fs-write",
        "delete",
        "delete",
        Some(Text),
        Some(U32)
    ),
    operation!(
        "fs_write",
        "fs-write",
        "move",
        "move",
        Some(Text),
        Some(U32)
    ),
    operation!(
        "fs_write",
        "fs-write",
        "rename",
        "rename",
        Some(Text),
        Some(U32)
    ),
    operation!("http", "http", "body_len", "body-len", Some(U32), Some(S32)),
    operation!(
        "http",
        "http",
        "body_copy",
        "body-copy",
        Some(U32),
        Some(Text)
    ),
    operation!("custom", "custom", "granted", "granted", None, Some(U32)),
];

impl Operation {
    pub fn parameters(&self) -> impl Iterator<Item = (&'static str, ValueType)> {
        self.param
            .map(|p| ("value", p))
            .into_iter()
            .chain(matches!(self.name, "create" | "move" | "rename").then_some(("other", Text)))
    }
    pub fn indirect(&self) -> bool {
        matches!(self.result, Some(Text | Bytes | Line))
    }
    pub fn memory(&self) -> bool {
        self.indirect() || matches!(self.param, Some(Text | Bytes))
    }
    pub fn core_arity(&self) -> usize {
        match self.name {
            "read_into" | "read_line_into" => 2,
            _ => {
                self.parameters()
                    .map(|(_, p)| if matches!(p, Text | Bytes) { 2 } else { 1 })
                    .sum::<usize>()
                    + 2 * usize::from(self.indirect())
            }
        }
    }
}
pub const CUSTOM_INTERFACE: &str = "memobits:host/custom@1.0.0";

pub fn from_core(module: &str, name: &str) -> Option<&'static Operation> {
    OPERATIONS
        .iter()
        .find(|op| op.module == module && op.name == name)
}

pub fn from_component(interface: &str, member: &str) -> Option<&'static Operation> {
    OPERATIONS
        .iter()
        .find(|op| op.interface == interface && op.member == member)
}

pub fn callback_name(name: &str) -> String {
    use std::fmt::Write;
    let mut result = String::from("call-x");
    for byte in name.bytes() {
        write!(result, "{byte:02x}").unwrap();
    }
    result
}
