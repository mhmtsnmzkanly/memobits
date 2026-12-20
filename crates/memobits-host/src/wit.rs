//! Versioned, memory-independent Component imports shared by the compiler and runtime.
pub const LEGACY_CONSOLE: &str = "memobits:console/console";
pub const CONTRACT: &str = include_str!("../wit/host.wit");

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Scalar {
    S32,
    U32,
    S64,
}
use Scalar::*;

#[derive(Debug)]
pub struct Operation {
    pub module: &'static str,
    pub name: &'static str,
    pub interface: &'static str,
    pub member: &'static str,
    pub param: Option<Scalar>,
    pub result: Option<Scalar>,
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
];

pub fn from_core(module: &str, name: &str) -> Option<&'static Operation> {
    OPERATIONS
        .iter()
        .find(|op| op.module == module && op.name == name)
}

pub fn from_component(interface: &str, member: &str) -> Option<&'static Operation> {
    if interface == LEGACY_CONSOLE {
        if !matches!(
            member,
            "write-i32" | "read-scalar" | "write-scalar" | "console-granted"
        ) {
            return None;
        }
        return OPERATIONS
            .iter()
            .find(|op| op.module == crate::console::MODULE && op.member == member);
    }
    OPERATIONS
        .iter()
        .find(|op| op.interface == interface && op.member == member)
}
