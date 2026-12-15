//! Small, fuel-limited WebAssembly runner for zero-argument exports.
//! Bare Wasm exports use scalar results. Memobits application artifacts can
//! also carry a versioned adapter for compiler-known outcomes.
// Emission, lowering and ABI helpers carry their context explicitly (layout, frame,
// function, locals, ...). Bundling those into one-use parameter structs would
// add indirection without clarifying the code, so the lint is allowed here.
#![allow(clippy::too_many_arguments)]

// Both core engines use the same typed imports for a denied optional
// console. Even a guest that skips its permission check cannot invoke I/O.
macro_rules! link_console_permission {
    ($linker:ident, $caps:ident, $error:expr) => {{
        let denied = $caps.contains(&HostCapability::ConsoleDenied);
        if denied || $caps.contains(&HostCapability::ConsoleGranted) {
            $linker
                .func_wrap("memobits:console", "console_granted", move || {
                    i32::from(!denied)
                })
                .map_err(|e| RunError::Instantiate(e.to_string()))?;
        }
        if denied {
            for name in ["write_i32", "write_scalar"] {
                $linker
                    .func_wrap("memobits:console", name, |_: i32| -> Result<(), _> {
                        Err($error)
                    })
                    .map_err(|e| RunError::Instantiate(e.to_string()))?;
            }
            for name in ["read_scalar", "read_line_len"] {
                $linker
                    .func_wrap("memobits:console", name, || -> Result<i32, _> {
                        Err($error)
                    })
                    .map_err(|e| RunError::Instantiate(e.to_string()))?;
            }
            for name in ["write_str", "read_line_copy"] {
                $linker
                    .func_wrap(
                        "memobits:console",
                        name,
                        |_: i32, _: i32| -> Result<(), _> { Err($error) },
                    )
                    .map_err(|e| RunError::Instantiate(e.to_string()))?;
            }
            for name in ["read_into", "read_line_into"] {
                $linker
                    .func_wrap(
                        "memobits:console",
                        name,
                        |_: i32, _: i32| -> Result<i32, _> { Err($error) },
                    )
                    .map_err(|e| RunError::Instantiate(e.to_string()))?;
            }
        }
    }};
}

#[cfg(feature = "wasmtime")]
mod component_engine;
#[cfg(feature = "wasmtime")]
mod wasmtime_engine;
#[cfg(feature = "wasmtime")]
pub fn exec_with_capabilities(
    bytes: &[u8],
    export: &str,
    options: &RunOptions,
    capabilities: &[HostCapability],
) -> Result<RunValue, RunError> {
    if bytes.starts_with(b"\0asm\x0d\0\x01\0") {
        component_engine::run(bytes, export, options, capabilities)
    } else {
        wasmtime_engine::run_with_capabilities(bytes, export, options, capabilities)
    }
}

mod entry;
pub use entry::{EntryOutcome, EntrySuccess, ReturnedError, ReturnedErrorField};
use memobits_entry_abi as entry_abi;

// The byte count is the payload requested by the bridge, before rounding
// and block headers. Both execution engines report the same transfer step.
fn package_allocation_error(step: &str, length: u32) -> String {
    format!("package memory allocation failed: {step} requested {length} bytes")
}

mod wasmi_bridge;
use wasmi_bridge::*;
mod traps;
pub use traps::{
    custom_section, with_custom_section, with_trap_table, without_custom_section, SourceLocation,
    TrapReason, TrapTable, TRAP_SECTION,
};

use std::io::{BufRead as IoBufRead, Read as IoRead, Write as IoWrite};
use wasmi::{
    Caller, Config, Engine, Error as WasmiError, ExternType, Func, Linker, Memory, Module, Store,
    TrapCode, Val, ValType,
};

/// Export name of the backend's stack-exhaustion flag global (the value of
/// `memobits_wasm::STACK_OVERFLOW_EXPORT`; the runtime does not depend on the
/// backend crate).
const STACK_OVERFLOW_EXPORT: &str = "__mb_stack_overflow";

/// The default instruction fuel budget for a call: ten billion units.
///
/// Ordinary programs finish far below it, while runaway loops still end.
pub const DEFAULT_FUEL: u64 = 10_000_000_000;

/// Execution options for [`run_with`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RunOptions {
    /// The instruction fuel budget for module start-up and the call, or `None`
    /// for unlimited execution. Unlimited execution disables fuel metering
    /// entirely, so guest loops are not counted at all.
    pub fuel: Option<u64>,
}

/// Typed host capabilities that a caller explicitly enables for one run.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HostCapability {
    /// Link the console query as false and install only trapping I/O stubs.
    ConsoleDenied,
    /// Answer the immutable console grant query. I/O requires its own imports.
    ConsoleGranted,
    /// `memobits:console.write_i32(i32) -> unit` writes one signed integer to
    /// the host's standard output.
    ConsoleWriteI32,
    /// `memobits:console.read_scalar() -> u32` reads one UTF-8 Unicode scalar
    /// from standard input, returning `0x110000` at EOF.
    ConsoleReadScalar,
    /// `memobits:console.write_scalar(u32) -> unit` writes one Unicode scalar
    /// to standard output without adding a line ending.
    ConsoleWriteScalar,
    /// `memobits:console.write_str(ptr: i32, len: i32) -> unit` writes a UTF-8
    /// byte slice from exported linear memory to standard output without adding
    /// a line ending.
    ConsoleWriteStr,
    /// `memobits:console.read_line_len() -> i32` reads one line from standard
    /// input (without its `\n` or `\r\n`) and returns its UTF-8 byte length, or
    /// -1 at EOF; `memobits:console.read_line_copy(ptr: i32, len: i32) -> unit`
    /// then writes that pending line into exported linear memory. The guest
    /// reserves the storage between the two calls, so the host never allocates.
    ConsoleReadLine,
    /// `memobits:console.read_into(ptr: i32, len: i32) -> i32` reads at most
    /// `len` raw bytes from standard input into exported linear memory with one
    /// read and returns the count (0 at EOF). It never allocates and does not
    /// validate UTF-8.
    ConsoleReadInto,
    /// `memobits:console.read_line_into(ptr: i32, len: i32) -> i32` writes one
    /// stdin line without its `\n` or `\r\n` into `[ptr, ptr + len)` and returns
    /// its byte count, or -1 at EOF. A line longer than `len` is an error and
    /// is consumed. Bytes are not validated as UTF-8.
    ConsoleReadLineInto,
}

/// Sentinel outside Unicode's scalar-value range, used to report EOF.
pub const CONSOLE_EOF_SCALAR: u32 = 0x11_0000;

fn read_console_scalar() -> std::io::Result<u32> {
    let stdin = std::io::stdin();
    let mut input = stdin.lock();
    let mut first = [0; 1];
    if input.read(&mut first)? == 0 {
        return Ok(CONSOLE_EOF_SCALAR);
    }
    let width = match first[0] {
        0x00..=0x7f => 1,
        0xc2..=0xdf => 2,
        0xe0..=0xef => 3,
        0xf0..=0xf4 => 4,
        _ => {
            return Err(std::io::Error::new(
                std::io::ErrorKind::InvalidData,
                "invalid UTF-8 on standard input",
            ));
        }
    };
    let mut bytes = [0; 4];
    bytes[0] = first[0];
    if width > 1 {
        input.read_exact(&mut bytes[1..width]).map_err(|_| {
            std::io::Error::new(
                std::io::ErrorKind::InvalidData,
                "truncated UTF-8 on standard input",
            )
        })?;
    }
    let text = std::str::from_utf8(&bytes[..width]).map_err(|_| {
        std::io::Error::new(
            std::io::ErrorKind::InvalidData,
            "invalid UTF-8 on standard input",
        )
    })?;
    let mut scalars = text.chars();
    let scalar = scalars.next().expect("a UTF-8 scalar has nonzero width");
    debug_assert!(scalars.next().is_none());
    Ok(scalar as u32)
}

fn write_console_scalar(value: u32) -> std::io::Result<()> {
    let scalar = char::from_u32(value).ok_or_else(|| {
        std::io::Error::new(
            std::io::ErrorKind::InvalidInput,
            "invalid Unicode scalar value",
        )
    })?;
    let mut bytes = [0; 4];
    let encoded = scalar.encode_utf8(&mut bytes);
    let mut stdout = std::io::stdout().lock();
    stdout.write_all(encoded.as_bytes())?;
    stdout.flush()
}

fn write_console_str(bytes: &[u8]) -> std::io::Result<()> {
    let text = std::str::from_utf8(bytes).map_err(|_| {
        std::io::Error::new(
            std::io::ErrorKind::InvalidInput,
            "invalid UTF-8 string passed to memobits:console.write_str",
        )
    })?;
    let mut stdout = std::io::stdout().lock();
    stdout.write_all(text.as_bytes())?;
    stdout.flush()
}

/// Line read by `read_line_len` and not yet delivered by `read_line_copy`.
static PENDING_LINE: std::sync::Mutex<Option<Vec<u8>>> = std::sync::Mutex::new(None);

fn invalid_line(message: &str) -> std::io::Error {
    std::io::Error::new(std::io::ErrorKind::InvalidData, message.to_owned())
}

/// Read one line from standard input and keep it pending. Returns its byte
/// length without the line ending, or -1 at EOF. Shares stdin's buffer with
/// `read_scalar`, so the two can be mixed.
fn console_line_len() -> std::io::Result<i32> {
    let mut line = Vec::new();
    let read = {
        let stdin = std::io::stdin();
        let mut input = stdin.lock();
        input.read_until(b'\n', &mut line)?
    };
    if read == 0 {
        *PENDING_LINE.lock().expect("pending line lock") = None;
        return Ok(-1);
    }
    if line.last() == Some(&b'\n') {
        line.pop();
        if line.last() == Some(&b'\r') {
            line.pop();
        }
    }
    if std::str::from_utf8(&line).is_err() {
        return Err(invalid_line("invalid UTF-8 on standard input"));
    }
    let length =
        i32::try_from(line.len()).map_err(|_| invalid_line("standard input line is too long"))?;
    *PENDING_LINE.lock().expect("pending line lock") = Some(line);
    Ok(length)
}

/// Copy the pending line into guest memory at `ptr`; `len` must equal the
/// length reported by `console_line_len`.
fn console_line_copy(memory: &mut [u8], ptr: i32, len: i32) -> std::io::Result<()> {
    let line = PENDING_LINE
        .lock()
        .expect("pending line lock")
        .take()
        .ok_or_else(|| invalid_line("memobits:console.read_line_copy without a pending line"))?;
    if usize::try_from(len).ok() != Some(line.len()) {
        return Err(invalid_line(
            "memobits:console.read_line_copy length mismatch",
        ));
    }
    let start = ptr as u32 as usize;
    let end = start
        .checked_add(line.len())
        .ok_or_else(|| invalid_line("memobits:console.read_line_copy pointer overflow"))?;
    let target = memory
        .get_mut(start..end)
        .ok_or_else(|| invalid_line("memobits:console.read_line_copy range out of bounds"))?;
    target.copy_from_slice(&line);
    Ok(())
}

fn guest_range(
    memory: &mut [u8],
    ptr: i32,
    len: i32,
    name: &str,
) -> std::io::Result<std::ops::Range<usize>> {
    let start = ptr as u32 as usize;
    let count = len as u32 as usize;
    let end = start
        .checked_add(count)
        .ok_or_else(|| invalid_line(&format!("memobits:console.{name} pointer overflow")))?;
    if end > memory.len() {
        return Err(invalid_line(&format!(
            "memobits:console.{name} range out of bounds"
        )));
    }
    Ok(start..end)
}

/// One raw `read` from stdin into guest memory. Returns the byte count; zero
/// means EOF (or an empty buffer).
fn console_read_into(memory: &mut [u8], ptr: i32, len: i32) -> std::io::Result<i32> {
    let range = guest_range(memory, ptr, len, "read_into")?;
    let count = std::io::stdin().lock().read(&mut memory[range])?;
    Ok(count as i32)
}

/// One stdin line, without its ending, into guest memory. Returns the byte
/// count or -1 at EOF; a line that does not fit is an error.
fn console_read_line_into(memory: &mut [u8], ptr: i32, len: i32) -> std::io::Result<i32> {
    let range = guest_range(memory, ptr, len, "read_line_into")?;
    let mut line = Vec::new();
    let read = std::io::stdin().lock().read_until(b'\n', &mut line)?;
    if read == 0 {
        return Ok(-1);
    }
    if line.last() == Some(&b'\n') {
        line.pop();
        if line.last() == Some(&b'\r') {
            line.pop();
        }
    }
    if line.len() > range.len() {
        return Err(invalid_line(
            "memobits:console.read_line_into line is longer than the buffer",
        ));
    }
    memory[range.start..range.start + line.len()].copy_from_slice(&line);
    Ok(line.len() as i32)
}

impl Default for RunOptions {
    /// Metered execution with [`DEFAULT_FUEL`].
    fn default() -> Self {
        Self {
            fuel: Some(DEFAULT_FUEL),
        }
    }
}

/// A scalar Wasm result or a decoded Memobits entry outcome.
#[derive(Clone, Debug, PartialEq)]
pub enum RunValue {
    /// The function returned no Wasm values.
    Unit,
    I32(i32),
    I64(i64),
    F32(f32),
    F64(f64),
    /// A UTF-8 string returned by a Component export.
    String(String),
    Outcome(EntryOutcome),
    /// A standalone primitive optional application entry.
    Option(Option<EntrySuccess>),
    /// A two-level scalar option application entry.
    NestedOption(Option<Option<EntrySuccess>>),
    /// A three-to-sixteen-level scalar option entry. `some_depth` counts the
    /// leading `Some` variants; `value` is absent when the terminal variant is
    /// `None`.
    DeepOption {
        some_depth: u8,
        value: Option<EntrySuccess>,
    },
}

/// An error while validating, instantiating, or calling a module.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RunError {
    /// The module could not be parsed or validated.
    Validate(String),
    /// The module requires a host import that was not explicitly enabled.
    UnsupportedImport { module: String, name: String },
    /// The module could not be instantiated.
    Instantiate(String),
    /// The requested name is absent or does not refer to a function.
    MissingExport(String),
    /// The function has parameters or an unsupported result signature.
    Signature(String),
    /// Entry adapter metadata, signature, or returned storage is malformed.
    EntryAbi(String),
    /// The guest exhausted the execution fuel budget.
    FuelExhausted,
    /// The guest trapped while running.
    Trap(String),
    /// The guest ran out of its configured stack (`[host.<name>].stack_size`).
    StackOverflow,
    /// A checked operation failed (overflow, division by zero, array bounds).
    /// `location` is known when the module carries a `memobits.traps` table.
    Checked {
        reason: TrapReason,
        location: Option<SourceLocation>,
    },
}

impl std::fmt::Display for RunError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Validate(message) => write!(f, "invalid WebAssembly module: {message}"),
            Self::UnsupportedImport { module, name } => {
                write!(f, "unsupported WebAssembly import '{module}.{name}'")
            }
            Self::Instantiate(message) => {
                write!(f, "could not instantiate WebAssembly module: {message}")
            }
            Self::MissingExport(name) => write!(f, "missing function export '{name}'"),
            Self::Signature(message) => write!(f, "unsupported function signature: {message}"),
            Self::EntryAbi(message) => write!(f, "invalid Memobits entry adapter: {message}"),
            Self::FuelExhausted => f.write_str("WebAssembly execution fuel exhausted"),
            Self::Trap(message) => write!(f, "WebAssembly execution trapped: {message}"),
            Self::Checked { reason, location } => {
                f.write_str(reason.message())?;
                match location {
                    Some(location) => {
                        write!(f, " at {}:{}:{}", location.file, location.line, location.column)
                    }
                    None => Ok(()),
                }
            }
            Self::StackOverflow => f.write_str(
                "stack overflow: the program exhausted its stack; raise [host.<name>].stack_size or reduce recursion depth",
            ),
        }
    }
}

impl std::error::Error for RunError {}

/// The names of a module's function exports, in module order.
pub fn exported_functions(bytes: &[u8]) -> Result<Vec<String>, RunError> {
    let engine = Engine::new(&Config::default());
    let module =
        Module::new(&engine, bytes).map_err(|error| RunError::Validate(error.to_string()))?;
    Ok(module
        .exports()
        .filter(|export| matches!(export.ty(), ExternType::Func(_)))
        .map(|export| export.name().to_owned())
        .collect())
}

/// Validate, instantiate, and call a zero-parameter Wasm function export.
///
/// Validate, instantiate, and call a zero-parameter Wasm function export with
/// the default options: metered execution under [`DEFAULT_FUEL`].
pub fn run(bytes: &[u8], export: &str) -> Result<RunValue, RunError> {
    run_with(bytes, export, &RunOptions::default())
}

/// Validate, instantiate, and call a zero-parameter Wasm function export.
///
/// With `options.fuel == Some(n)` the module is compiled with fuel metering
/// and start-up plus the call share `n` fuel units. With `None` fuel metering
/// is not enabled at all. Modules with imports are rejected before
/// instantiation.
pub fn run_with(bytes: &[u8], export: &str, options: &RunOptions) -> Result<RunValue, RunError> {
    run_with_capabilities(bytes, export, options, &[])
}

/// Run a module with the explicitly enabled, typed host capabilities.
pub fn run_with_capabilities(
    bytes: &[u8],
    export: &str,
    options: &RunOptions,
    capabilities: &[HostCapability],
) -> Result<RunValue, RunError> {
    let bundled = memobits_package_abi::bundled_dependencies(bytes)
        .map_err(|error| RunError::Validate(error.to_string()))?;
    let bundled_exports = bundled
        .iter()
        .map(|dependency| {
            (
                dependency.module.as_str(),
                dependency
                    .exports
                    .iter()
                    .map(String::as_str)
                    .collect::<std::collections::BTreeSet<_>>(),
            )
        })
        .collect::<std::collections::BTreeMap<_, _>>();
    let mut config = Config::default();
    config.consume_fuel(options.fuel.is_some());
    config.ignore_custom_sections(true);
    let engine = Engine::new(&config);
    let module =
        Module::new(&engine, bytes).map_err(|error| RunError::Validate(error.to_string()))?;

    for import in module.imports() {
        let enabled = console_import_enabled(&import, capabilities)
            || (matches!(import.ty(), ExternType::Func(_))
                && bundled_exports
                    .get(import.module())
                    .is_some_and(|exports| exports.contains(import.name())));
        if !enabled {
            return Err(RunError::UnsupportedImport {
                module: import.module().to_owned(),
                name: import.name().to_owned(),
            });
        }
    }

    let app_metadata = entry::application_metadata(bytes, export)?;
    let metadata = match app_metadata {
        Some(metadata) => Some(metadata),
        None => entry::library_metadata(bytes, export)?,
    };
    let export_type = module
        .get_export(export)
        .ok_or_else(|| RunError::MissingExport(export.to_owned()))?;
    let function_type = match export_type {
        ExternType::Func(function_type) => function_type,
        _ => return Err(RunError::MissingExport(export.to_owned())),
    };
    if app_metadata.is_none() && !function_type.params().is_empty() {
        return Err(RunError::Signature(format!(
            "'{export}' takes {} parameter(s); this runner accepts no arguments",
            function_type.params().len()
        )));
    }
    if metadata.is_some() {
        if !function_type.params().is_empty()
            || function_type.results() != [ValType::I32, ValType::I32]
        {
            return Err(entry::invalid("unexpected entry function signature"));
        }
        if !matches!(
            module.get_export(entry_abi::MEMORY_EXPORT),
            Some(ExternType::Memory(memory)) if !memory.is_64()
        ) {
            return Err(entry::invalid("missing 32-bit entry memory export"));
        }
    } else {
        match function_type.results() {
            [] | [ValType::I32 | ValType::I64 | ValType::F32 | ValType::F64] => {}
            [ty] => {
                return Err(RunError::Signature(format!(
                    "'{export}' returns an unsupported Wasm type {ty:?}"
                )));
            }
            _ => {
                return Err(RunError::Signature(format!(
                    "'{export}' returns multiple values"
                )));
            }
        }
    }

    let mut store = Store::new(&engine, ());
    if let Some(fuel) = options.fuel {
        store
            .set_fuel(fuel)
            .map_err(|error| RunError::Instantiate(error.to_string()))?;
    }
    let mut linker = Linker::new(&engine);
    link_console_permission!(
        linker,
        capabilities,
        WasmiError::new("console permission denied")
    );
    if capabilities.contains(&HostCapability::ConsoleWriteI32) {
        linker
            .func_wrap("memobits:console", "write_i32", |value: i32| {
                let _ = writeln!(std::io::stdout().lock(), "Host i32: {value}");
            })
            .map_err(|error| RunError::Instantiate(error.to_string()))?;
    }
    if capabilities.contains(&HostCapability::ConsoleReadScalar) {
        linker
            .func_wrap("memobits:console", "read_scalar", || {
                read_console_scalar()
                    .map(|scalar| scalar as i32)
                    .map_err(|error| WasmiError::new(error.to_string()))
            })
            .map_err(|error| RunError::Instantiate(error.to_string()))?;
    }
    if capabilities.contains(&HostCapability::ConsoleWriteScalar) {
        linker
            .func_wrap("memobits:console", "write_scalar", |value: i32| {
                write_console_scalar(value as u32)
                    .map_err(|error| WasmiError::new(error.to_string()))
            })
            .map_err(|error| RunError::Instantiate(error.to_string()))?;
    }
    if capabilities.contains(&HostCapability::ConsoleWriteStr) {
        linker
            .func_wrap(
                "memobits:console",
                "write_str",
                |caller: Caller<'_, ()>, ptr: i32, len: i32| -> Result<(), WasmiError> {
                    let memory = caller
                        .get_export(entry_abi::MEMORY_EXPORT)
                        .and_then(|export| export.into_memory())
                        .ok_or_else(|| {
                            WasmiError::new(
                                "memobits:console.write_str requires an exported linear memory",
                            )
                        })?;
                    let start = ptr as u32;
                    let count = len as u32;
                    let end = start.checked_add(count).ok_or_else(|| {
                        WasmiError::new("memobits:console.write_str pointer overflow")
                    })?;
                    let data = memory.data(&caller);
                    let slice = data.get(start as usize..end as usize).ok_or_else(|| {
                        WasmiError::new("memobits:console.write_str range out of bounds")
                    })?;
                    write_console_str(slice).map_err(|error| WasmiError::new(error.to_string()))
                },
            )
            .map_err(|error| RunError::Instantiate(error.to_string()))?;
    }
    if capabilities.contains(&HostCapability::ConsoleReadLine) {
        linker
            .func_wrap("memobits:console", "read_line_len", || {
                console_line_len().map_err(|error| WasmiError::new(error.to_string()))
            })
            .map_err(|error| RunError::Instantiate(error.to_string()))?;
        linker
            .func_wrap(
                "memobits:console",
                "read_line_copy",
                |mut caller: Caller<'_, ()>, ptr: i32, len: i32| -> Result<(), WasmiError> {
                    let memory = caller
                        .get_export(entry_abi::MEMORY_EXPORT)
                        .and_then(|export| export.into_memory())
                        .ok_or_else(|| {
                            WasmiError::new(
                                "memobits:console.read_line_copy requires an exported linear memory",
                            )
                        })?;
                    console_line_copy(memory.data_mut(&mut caller), ptr, len)
                        .map_err(|error| WasmiError::new(error.to_string()))
                },
            )
            .map_err(|error| RunError::Instantiate(error.to_string()))?;
    }
    if capabilities.contains(&HostCapability::ConsoleReadInto) {
        linker
            .func_wrap(
                "memobits:console",
                "read_into",
                |mut caller: Caller<'_, ()>, ptr: i32, len: i32| -> Result<i32, WasmiError> {
                    let memory = caller
                        .get_export(entry_abi::MEMORY_EXPORT)
                        .and_then(|export| export.into_memory())
                        .ok_or_else(|| {
                            WasmiError::new(
                                "memobits:console.read_into requires an exported linear memory",
                            )
                        })?;
                    console_read_into(memory.data_mut(&mut caller), ptr, len)
                        .map_err(|error| WasmiError::new(error.to_string()))
                },
            )
            .map_err(|error| RunError::Instantiate(error.to_string()))?;
    }
    if capabilities.contains(&HostCapability::ConsoleReadLineInto) {
        linker
            .func_wrap(
                "memobits:console",
                "read_line_into",
                |mut caller: Caller<'_, ()>, ptr: i32, len: i32| -> Result<i32, WasmiError> {
                    let memory = caller
                        .get_export(entry_abi::MEMORY_EXPORT)
                        .and_then(|export| export.into_memory())
                        .ok_or_else(|| {
                            WasmiError::new(
                                "memobits:console.read_line_into requires an exported linear memory",
                            )
                        })?;
                    console_read_line_into(memory.data_mut(&mut caller), ptr, len)
                        .map_err(|error| WasmiError::new(error.to_string()))
                },
            )
            .map_err(|error| RunError::Instantiate(error.to_string()))?;
    }
    instantiate_package_dependencies(&engine, &mut store, &mut linker, &bundled, capabilities)?;
    let instance = linker
        .instantiate_and_start(&mut store, &module)
        .map_err(classify_instantiation)?;
    let function = instance
        .get_func(&store, export)
        .ok_or_else(|| RunError::MissingExport(export.to_owned()))?;
    let mut results = function_type
        .results()
        .iter()
        .copied()
        .map(Val::default_for_ty)
        .collect::<Vec<_>>();
    if let Err(error) = function.call(&mut store, &[], &mut results) {
        // Stack exhaustion sets an exported flag global before trapping, which
        // is how it is told apart from other `unreachable` traps.
        let overflowed = instance
            .get_global(&store, STACK_OVERFLOW_EXPORT)
            .is_some_and(|flag| flag.get(&store).i32() == Some(1));
        let record = instance
            .get_global(&store, traps::TRAP_EXPORT)
            .and_then(|global| global.get(&store).i32())
            .unwrap_or(0);
        return Err(
            if overflowed && error.as_trap_code() != Some(TrapCode::OutOfFuel) {
                RunError::StackOverflow
            } else {
                checked_trap(&error, record, bytes).unwrap_or_else(|| classify_call(error))
            },
        );
    }
    if let Some(metadata) = metadata {
        let [Val::I32(address), Val::I32(size)] = results.as_slice() else {
            unreachable!("validated entry adapter signature");
        };
        let memory = instance
            .get_memory(&store, entry_abi::MEMORY_EXPORT)
            .ok_or_else(|| entry::invalid("missing entry memory"))?;
        return entry::decode(metadata, memory.data(&store), *address as u32, *size as u32);
    }
    match results.into_iter().next() {
        None => Ok(RunValue::Unit),
        Some(Val::I32(value)) => Ok(RunValue::I32(value)),
        Some(Val::I64(value)) => Ok(RunValue::I64(value)),
        Some(Val::F32(value)) => Ok(RunValue::F32(value.to_float())),
        Some(Val::F64(value)) => Ok(RunValue::F64(value.to_float())),
        Some(value) => Err(RunError::Signature(format!(
            "'{export}' returns unsupported Wasm type {:?}",
            value.ty()
        ))),
    }
}

fn instantiate_package_dependencies(
    engine: &Engine,
    store: &mut Store<()>,
    linker: &mut Linker<()>,
    dependencies: &[memobits_package_abi::BundledDependency],
    capabilities: &[HostCapability],
) -> Result<(), RunError> {
    let mut pending = dependencies
        .iter()
        .map(|dependency| {
            Module::new(engine, &dependency.wasm)
                .map(|module| (dependency, module))
                .map_err(|error| RunError::Validate(error.to_string()))
        })
        .collect::<Result<Vec<_>, _>>()?;
    let known_exports = dependencies
        .iter()
        .map(|dependency| {
            (
                dependency.module.as_str(),
                dependency
                    .exports
                    .iter()
                    .map(String::as_str)
                    .collect::<std::collections::BTreeSet<_>>(),
            )
        })
        .collect::<std::collections::BTreeMap<_, _>>();
    let mut instantiated = std::collections::BTreeSet::new();
    while !pending.is_empty() {
        let ready = pending.iter().position(|(_, module)| {
            module.imports().all(|import| {
                if import.module() == "memobits:console" {
                    return console_import_enabled(&import, capabilities);
                }
                known_exports
                    .get(import.module())
                    .is_some_and(|exports| exports.contains(import.name()))
                    && instantiated.contains(import.module())
            })
        });
        let Some(index) = ready else {
            let (_, module) = &pending[0];
            if let Some(import) = module.imports().find(|import| {
                import.module() != "memobits:console"
                    && !known_exports.contains_key(import.module())
            }) {
                return Err(RunError::UnsupportedImport {
                    module: import.module().into(),
                    name: import.name().into(),
                });
            }
            return Err(RunError::Instantiate(
                "binary package dependency cycle or unresolved import".into(),
            ));
        };
        let (dependency, module) = pending.remove(index);
        let instance = linker
            .instantiate_and_start(&mut *store, &module)
            .map_err(classify_instantiation)?;
        let interface = memobits_package_abi::PackageInterface::from_wasm(&dependency.wasm)
            .map_err(|error| RunError::Validate(error.to_string()))?;
        for alias in &dependency.exports {
            let export = interface
                .exports
                .iter()
                .find(|export| export.alias == *alias)
                .ok_or_else(|| RunError::Validate(format!("missing package export '{alias}'")))?;
            let function = instance
                .get_func(&*store, alias)
                .ok_or_else(|| RunError::Validate(format!("missing Wasm function '{alias}'")))?;
            let needs_package_bridge = export
                .signature
                .result
                .as_ref()
                .is_some_and(memobits_package_abi::ValueType::is_owned_aggregate)
                || export.signature.parameters.iter().any(|parameter| {
                    parameter.ty.is_owned_aggregate()
                        || parameter.access != memobits_package_abi::ParameterAccess::Owned
                });
            let function = if needs_package_bridge {
                string_package_bridge(
                    &mut *store,
                    &instance,
                    function,
                    &export.signature,
                    &interface.types,
                    &interface.enums,
                )?
            } else {
                function
            };
            linker
                .define(&dependency.module, alias, function)
                .map_err(|error| RunError::Instantiate(error.to_string()))?;
        }
        instantiated.insert(dependency.module.clone());
    }
    Ok(())
}

fn string_package_bridge(
    store: &mut Store<()>,
    instance: &wasmi::Instance,
    target: Func,
    signature: &memobits_package_abi::FunctionSignature,
    package_types: &[memobits_package_abi::PackageType],
    package_enums: &[memobits_package_abi::PackageEnum],
) -> Result<Func, RunError> {
    use memobits_package_abi::{
        ValueType, PACKAGE_MEMORY_EXPORT, PACKAGE_RELEASE_EXPORT, PACKAGE_RESERVE_EXPORT,
    };

    let memory = instance
        .get_memory(&*store, PACKAGE_MEMORY_EXPORT)
        .ok_or_else(|| {
            RunError::Validate("owned aggregate package is missing its memory export".into())
        })?;
    let release = instance
        .get_func(&*store, PACKAGE_RELEASE_EXPORT)
        .ok_or_else(|| {
            RunError::Validate("owned aggregate package is missing its release export".into())
        })?;
    let reserve = instance
        .get_func(&*store, PACKAGE_RESERVE_EXPORT)
        .ok_or_else(|| {
            RunError::Validate("owned aggregate package is missing its reserve export".into())
        })?;
    let string_parameters = signature
        .parameters
        .iter()
        .enumerate()
        .filter_map(|(index, parameter)| {
            (parameter.ty == ValueType::String
                && parameter.access == memobits_package_abi::ParameterAccess::Owned)
                .then_some(index)
        })
        .collect::<Vec<_>>();
    let list_parameters = signature
        .parameters
        .iter()
        .enumerate()
        .filter_map(|(index, parameter)| match &parameter.ty {
            ValueType::List(element)
                if parameter.access == memobits_package_abi::ParameterAccess::Owned =>
            {
                Some((index, ValueType::List(element.clone())))
            }
            _ => None,
        })
        .collect::<Vec<_>>();
    let record_parameters = signature
        .parameters
        .iter()
        .enumerate()
        .filter_map(|(index, parameter)| match &parameter.ty {
            ValueType::Record { .. } | ValueType::Enum { .. } | ValueType::Array { .. }
                if parameter.access == memobits_package_abi::ParameterAccess::Owned =>
            {
                Some((index, parameter.ty.clone()))
            }
            _ => None,
        })
        .collect::<Vec<_>>();
    let reference_parameters = signature
        .parameters
        .iter()
        .enumerate()
        .filter_map(|(index, parameter)| {
            (parameter.access != memobits_package_abi::ParameterAccess::Owned)
                .then_some((index, parameter.ty.clone()))
        })
        .collect::<Vec<_>>();
    let package_types = package_types.to_vec();
    let package_enums = package_enums.to_vec();
    let owned_result = signature
        .result
        .as_ref()
        .filter(|ty| ty.is_owned_aggregate())
        .cloned();
    let parameter_count = signature.parameters.len();
    let ty = target.ty(&*store);

    Ok(Func::new(
        &mut *store,
        ty,
        move |mut caller, parameters, results| {
            let caller_memory = caller
                .get_export(PACKAGE_MEMORY_EXPORT)
                .and_then(|export| export.into_memory())
                .ok_or_else(|| WasmiError::new("caller is missing its package bridge memory"))?;
            let caller_reserve = caller
                .get_export(PACKAGE_RESERVE_EXPORT)
                .and_then(|export| export.into_func())
                .ok_or_else(|| WasmiError::new("caller is missing its package reserve export"))?;
            let caller_release = caller
                .get_export(PACKAGE_RELEASE_EXPORT)
                .and_then(|export| export.into_func())
                .ok_or_else(|| WasmiError::new("caller is missing its package release export"))?;
            let mut target_parameters = parameters.to_vec();
            let mut temporary_allocations = Vec::with_capacity(string_parameters.len() + 1);
            let mut temporary_lists = Vec::with_capacity(
                list_parameters.len() + record_parameters.len() + reference_parameters.len(),
            );
            for &index in &string_parameters {
                let source = match parameters.get(index) {
                    Some(Val::I32(pointer)) => *pointer as u32,
                    _ => {
                        return Err(WasmiError::new(
                            "String package argument is not an i32 pointer",
                        ));
                    }
                };
                let copied = copy_string_into_package(
                    &mut caller,
                    caller_memory,
                    source,
                    memory,
                    reserve,
                    release,
                    caller_release,
                );
                let (descriptor, data_block, cell_block) = match copied {
                    Ok(copied) => copied,
                    Err(error) => {
                        release_pending_string_inputs(
                            &mut caller,
                            release,
                            &temporary_allocations,
                        )?;
                        return Err(error);
                    }
                };
                target_parameters[index] = Val::I32(descriptor as i32);
                temporary_allocations.push((data_block, cell_block));
            }

            for (index, list_type) in &list_parameters {
                let source = match parameters.get(*index) {
                    Some(Val::I32(pointer)) => *pointer as u32,
                    _ => {
                        release_pending_list_inputs(
                            &mut caller,
                            memory,
                            release,
                            &mut temporary_lists,
                            &package_types,
                            &package_enums,
                        )?;
                        release_pending_string_inputs(
                            &mut caller,
                            release,
                            &temporary_allocations,
                        )?;
                        return Err(WasmiError::new(
                            "List package argument is not an i32 pointer",
                        ));
                    }
                };
                let block = match reserve_package(
                    &mut caller,
                    reserve,
                    12,
                    "callee List argument descriptor",
                ) {
                    Ok(block) => block,
                    Err(error) => {
                        release_pending_list_inputs(
                            &mut caller,
                            memory,
                            release,
                            &mut temporary_lists,
                            &package_types,
                            &package_enums,
                        )?;
                        release_pending_string_inputs(
                            &mut caller,
                            release,
                            &temporary_allocations,
                        )?;
                        return Err(error);
                    }
                };
                let descriptor = match block.checked_add(8) {
                    Some(descriptor) => descriptor,
                    None => {
                        release_package(&mut caller, release, block)?;
                        release_pending_list_inputs(
                            &mut caller,
                            memory,
                            release,
                            &mut temporary_lists,
                            &package_types,
                            &package_enums,
                        )?;
                        release_pending_string_inputs(
                            &mut caller,
                            release,
                            &temporary_allocations,
                        )?;
                        return Err(WasmiError::new("List descriptor address overflow"));
                    }
                };
                let copied = {
                    let mut access = WasmiPackageAccess {
                        caller: &mut caller,
                    };
                    memobits_package_abi::copy_owned_value_with_aggregates(
                        &mut access,
                        caller_memory,
                        source,
                        memory,
                        reserve,
                        release,
                        descriptor,
                        list_type,
                        &package_types,
                        &package_enums,
                    )
                    .map_err(|error| format!("callee argument copy: {error}"))
                };
                if let Err(error) = copied {
                    release_package(&mut caller, release, block)?;
                    release_pending_list_inputs(
                        &mut caller,
                        memory,
                        release,
                        &mut temporary_lists,
                        &package_types,
                        &package_enums,
                    )?;
                    release_pending_string_inputs(&mut caller, release, &temporary_allocations)?;
                    return Err(WasmiError::new(error));
                }
                {
                    let mut access = WasmiPackageAccess {
                        caller: &mut caller,
                    };
                    memobits_package_abi::release_owned_value_with_aggregates(
                        &mut access,
                        caller_memory,
                        source,
                        caller_release,
                        list_type,
                        &package_types,
                        &package_enums,
                    )
                    .map_err(WasmiError::new)?;
                }
                target_parameters[*index] = Val::I32(descriptor as i32);
                temporary_lists.push((descriptor, block, list_type.clone(), true));
            }

            for (index, record_type) in &record_parameters {
                let size = memobits_package_abi::value_storage_size(
                    record_type,
                    &package_types,
                    &package_enums,
                )
                .map_err(WasmiError::new)?;
                let source = match parameters.get(*index) {
                    Some(Val::I32(pointer)) => *pointer as u32,
                    _ => {
                        return Err(WasmiError::new(
                            "record package argument is not an i32 pointer",
                        ));
                    }
                };
                let block =
                    match reserve_package(&mut caller, reserve, size, "callee record argument") {
                        Ok(block) => block,
                        Err(error) => {
                            release_pending_list_inputs(
                                &mut caller,
                                memory,
                                release,
                                &mut temporary_lists,
                                &package_types,
                                &package_enums,
                            )?;
                            release_pending_string_inputs(
                                &mut caller,
                                release,
                                &temporary_allocations,
                            )?;
                            return Err(error);
                        }
                    };
                let pointer = block
                    .checked_add(8)
                    .ok_or_else(|| WasmiError::new("record address overflow"))?;
                let copied = {
                    let mut access = WasmiPackageAccess {
                        caller: &mut caller,
                    };
                    memobits_package_abi::copy_owned_value_with_aggregates(
                        &mut access,
                        caller_memory,
                        source,
                        memory,
                        reserve,
                        release,
                        pointer,
                        record_type,
                        &package_types,
                        &package_enums,
                    )
                    .map_err(|error| format!("callee argument copy: {error}"))
                };
                if let Err(error) = copied {
                    release_package(&mut caller, release, block)?;
                    release_pending_list_inputs(
                        &mut caller,
                        memory,
                        release,
                        &mut temporary_lists,
                        &package_types,
                        &package_enums,
                    )?;
                    release_pending_string_inputs(&mut caller, release, &temporary_allocations)?;
                    return Err(WasmiError::new(error));
                }
                {
                    let mut access = WasmiPackageAccess {
                        caller: &mut caller,
                    };
                    memobits_package_abi::release_owned_value_with_aggregates(
                        &mut access,
                        caller_memory,
                        source,
                        caller_release,
                        record_type,
                        &package_types,
                        &package_enums,
                    )
                    .map_err(WasmiError::new)?;
                }
                target_parameters[*index] = Val::I32(pointer as i32);
                temporary_lists.push((pointer, block, record_type.clone(), true));
            }

            for (index, reference_type) in &reference_parameters {
                let source = match parameters.get(*index) {
                    Some(Val::I32(pointer)) => *pointer as u32,
                    _ => {
                        release_pending_list_inputs(
                            &mut caller,
                            memory,
                            release,
                            &mut temporary_lists,
                            &package_types,
                            &package_enums,
                        )?;
                        release_pending_string_inputs(
                            &mut caller,
                            release,
                            &temporary_allocations,
                        )?;
                        return Err(WasmiError::new(
                            "borrowed package argument is not an i32 pointer",
                        ));
                    }
                };
                let size = memobits_package_abi::value_storage_size(
                    reference_type,
                    &package_types,
                    &package_enums,
                )
                .map_err(WasmiError::new)?;
                let block = match reserve_package(
                    &mut caller,
                    reserve,
                    size,
                    "callee reference argument",
                ) {
                    Ok(block) => block,
                    Err(error) => {
                        release_pending_list_inputs(
                            &mut caller,
                            memory,
                            release,
                            &mut temporary_lists,
                            &package_types,
                            &package_enums,
                        )?;
                        release_pending_string_inputs(
                            &mut caller,
                            release,
                            &temporary_allocations,
                        )?;
                        return Err(error);
                    }
                };
                let pointer = block
                    .checked_add(8)
                    .ok_or_else(|| WasmiError::new("borrowed package argument address overflow"))?;
                let copied = {
                    let mut access = WasmiPackageAccess {
                        caller: &mut caller,
                    };
                    memobits_package_abi::copy_value_with_aggregates(
                        &mut access,
                        caller_memory,
                        source,
                        memory,
                        reserve,
                        release,
                        pointer,
                        reference_type,
                        &package_types,
                        &package_enums,
                    )
                    .map_err(|error| format!("callee argument copy: {error}"))
                };
                if let Err(error) = copied {
                    release_package(&mut caller, release, block)?;
                    release_pending_list_inputs(
                        &mut caller,
                        memory,
                        release,
                        &mut temporary_lists,
                        &package_types,
                        &package_enums,
                    )?;
                    release_pending_string_inputs(&mut caller, release, &temporary_allocations)?;
                    return Err(WasmiError::new(error));
                }
                target_parameters[*index] = Val::I32(pointer as i32);
                temporary_lists.push((pointer, block, reference_type.clone(), false));
            }

            let result_cell = if let Some(result_type) = owned_result.as_ref() {
                let output = match parameters.get(parameter_count) {
                    Some(Val::I32(pointer)) => *pointer as u32,
                    _ => {
                        release_pending_list_inputs(
                            &mut caller,
                            memory,
                            release,
                            &mut temporary_lists,
                            &package_types,
                            &package_enums,
                        )?;
                        release_pending_string_inputs(
                            &mut caller,
                            release,
                            &temporary_allocations,
                        )?;
                        return Err(WasmiError::new(
                            "owned aggregate package result is missing its output cell",
                        ));
                    }
                };
                let result_size = memobits_package_abi::value_storage_size(
                    result_type,
                    &package_types,
                    &package_enums,
                )
                .map_err(WasmiError::new)?;
                let block = match reserve_package(
                    &mut caller,
                    reserve,
                    result_size,
                    "callee result storage",
                ) {
                    Ok(block) => block,
                    Err(error) => {
                        release_pending_list_inputs(
                            &mut caller,
                            memory,
                            release,
                            &mut temporary_lists,
                            &package_types,
                            &package_enums,
                        )?;
                        release_pending_string_inputs(
                            &mut caller,
                            release,
                            &temporary_allocations,
                        )?;
                        return Err(error);
                    }
                };
                let descriptor = match block.checked_add(8) {
                    Some(descriptor) => descriptor,
                    None => {
                        release_package(&mut caller, release, block)?;
                        release_pending_list_inputs(
                            &mut caller,
                            memory,
                            release,
                            &mut temporary_lists,
                            &package_types,
                            &package_enums,
                        )?;
                        release_pending_string_inputs(
                            &mut caller,
                            release,
                            &temporary_allocations,
                        )?;
                        return Err(WasmiError::new("owned aggregate result address overflow"));
                    }
                };
                target_parameters[parameter_count] = Val::I32(descriptor as i32);
                let borrowed_view = if result_type.borrowed_string_option().is_some()
                    || result_type.borrowed_string_record().is_some()
                    || result_type.borrowed_string_array().is_some()
                    || result_type.borrowed_string_enum().is_some()
                {
                    let caller_view = match parameters.get(parameter_count + 1) {
                        Some(Val::I32(pointer)) => *pointer as u32,
                        _ => {
                            release_package(&mut caller, release, block)?;
                            release_pending_list_inputs(
                                &mut caller,
                                memory,
                                release,
                                &mut temporary_lists,
                                &package_types,
                                &package_enums,
                            )?;
                            release_pending_string_inputs(
                                &mut caller,
                                release,
                                &temporary_allocations,
                            )?;
                            return Err(WasmiError::new(
                                "borrowed String result is missing its view output cell",
                            ));
                        }
                    };
                    let view_size = result_type
                        .borrowed_string_array()
                        .map(|(_, _, length)| length.saturating_mul(12))
                        .unwrap_or(12);
                    let view_block = match reserve_package(
                        &mut caller,
                        reserve,
                        view_size,
                        "callee borrowed string view",
                    ) {
                        Ok(block) => block,
                        Err(error) => {
                            release_package(&mut caller, release, block)?;
                            release_pending_list_inputs(
                                &mut caller,
                                memory,
                                release,
                                &mut temporary_lists,
                                &package_types,
                                &package_enums,
                            )?;
                            release_pending_string_inputs(
                                &mut caller,
                                release,
                                &temporary_allocations,
                            )?;
                            return Err(error);
                        }
                    };
                    let view_descriptor = match view_block.checked_add(8) {
                        Some(pointer) => pointer,
                        None => {
                            release_package(&mut caller, release, view_block)?;
                            release_package(&mut caller, release, block)?;
                            return Err(WasmiError::new("borrowed String view address overflow"));
                        }
                    };
                    target_parameters[parameter_count + 1] = Val::I32(view_descriptor as i32);
                    Some((view_descriptor, view_block, caller_view))
                } else {
                    None
                };
                Some((
                    descriptor,
                    block,
                    output,
                    result_type.clone(),
                    borrowed_view,
                ))
            } else {
                None
            };

            let call_result = target.call(&mut caller, &target_parameters, results);
            if let Err(error) = call_result {
                for (_, cell_block) in temporary_allocations {
                    release_package(&mut caller, release, cell_block)?;
                }
                release_borrowed_package_inputs(
                    &mut caller,
                    memory,
                    release,
                    &mut temporary_lists,
                    &package_types,
                    &package_enums,
                )?;
                if let Some((_, block, _, _, borrowed_view)) = result_cell {
                    release_package(&mut caller, release, block)?;
                    if let Some((_, view_block, _)) = borrowed_view {
                        release_package(&mut caller, release, view_block)?;
                    }
                }
                return Err(error);
            }
            for (_, cell_block) in temporary_allocations {
                release_package(&mut caller, release, cell_block)?;
            }
            let borrowed_result = result_cell.as_ref().is_some_and(|(_, _, _, ty, _)| {
                ty.borrowed_string_option().is_some()
                    || ty.borrowed_string_record().is_some()
                    || ty.borrowed_string_array().is_some()
                    || ty.borrowed_string_enum().is_some()
            });
            if !borrowed_result {
                release_borrowed_package_inputs(
                    &mut caller,
                    memory,
                    release,
                    &mut temporary_lists,
                    &package_types,
                    &package_enums,
                )?;
            }

            if let Some((descriptor, block, output, result_type, borrowed_view)) = result_cell {
                match result_type {
                    ValueType::String => copy_string_result_to_caller(
                        &mut caller,
                        memory,
                        release,
                        descriptor,
                        block,
                        caller_memory,
                        caller_reserve,
                        caller_release,
                        output,
                    )?,
                    ValueType::List(element) => {
                        let result_type = ValueType::List(element);
                        let copied = {
                            let mut access = WasmiPackageAccess {
                                caller: &mut caller,
                            };
                            memobits_package_abi::copy_owned_value_with_aggregates(
                                &mut access,
                                memory,
                                descriptor,
                                caller_memory,
                                caller_reserve,
                                caller_release,
                                output,
                                &result_type,
                                &package_types,
                                &package_enums,
                            )
                            .map_err(|error| format!("caller result copy: {error}"))
                        };
                        let cleanup = {
                            let mut access = WasmiPackageAccess {
                                caller: &mut caller,
                            };
                            memobits_package_abi::release_owned_value_with_aggregates(
                                &mut access,
                                memory,
                                descriptor,
                                release,
                                &result_type,
                                &package_types,
                                &package_enums,
                            )
                        };
                        release_package(&mut caller, release, block)?;
                        copied.map_err(WasmiError::new)?;
                        cleanup.map_err(WasmiError::new)?;
                    }
                    ValueType::BorrowedStringOptionRecord {
                        source_parameter,
                        depth,
                        ref module,
                        ref name,
                        ref field_path,
                    } => {
                        let (view_descriptor, view_block, caller_view) =
                            borrowed_view.expect("borrowed record result has a view cell");
                        let caller_source = match parameters.get(source_parameter as usize) {
                            Some(Val::I32(pointer)) => *pointer as u32,
                            _ => {
                                return Err(WasmiError::new(
                                    "borrowed String result source is not an i32 descriptor",
                                ))
                            }
                        };
                        let callee_source = match target_parameters.get(source_parameter as usize) {
                            Some(Val::I32(pointer)) => *pointer as u32,
                            _ => {
                                return Err(WasmiError::new(
                                    "callee borrowed String source is not an i32 descriptor",
                                ))
                            }
                        };
                        let copied = {
                            let mut access = WasmiPackageAccess {
                                caller: &mut caller,
                            };
                            memobits_package_abi::copy_owned_value_with_aggregates(
                                &mut access,
                                memory,
                                descriptor,
                                caller_memory,
                                caller_reserve,
                                caller_release,
                                output,
                                &result_type,
                                &package_types,
                                &package_enums,
                            )
                            .map_err(|error| format!("caller result copy: {error}"))
                        };
                        let rehomed = if copied.is_ok() {
                            let mut access = WasmiPackageAccess {
                                caller: &mut caller,
                            };
                            memobits_package_abi::rehome_borrowed_string_record_option_chain(
                                &mut access,
                                memory,
                                descriptor,
                                view_descriptor,
                                callee_source,
                                caller_memory,
                                output,
                                caller_view,
                                caller_source,
                                &package_types,
                                module,
                                name,
                                field_path,
                                depth,
                            )
                        } else {
                            Ok(())
                        };
                        let cleanup = {
                            let mut access = WasmiPackageAccess {
                                caller: &mut caller,
                            };
                            memobits_package_abi::release_owned_value_with_aggregates(
                                &mut access,
                                memory,
                                descriptor,
                                release,
                                &result_type,
                                &package_types,
                                &package_enums,
                            )
                        };
                        release_package(&mut caller, release, block)?;
                        release_package(&mut caller, release, view_block)?;
                        release_borrowed_package_inputs(
                            &mut caller,
                            memory,
                            release,
                            &mut temporary_lists,
                            &package_types,
                            &package_enums,
                        )?;
                        copied.map_err(WasmiError::new)?;
                        rehomed.map_err(WasmiError::new)?;
                        cleanup.map_err(WasmiError::new)?;
                    }
                    ValueType::BorrowedStringOptionEnum {
                        source_parameter,
                        depth,
                        ref module,
                        ref name,
                        variant_index,
                        field_index,
                    } => {
                        let (view_descriptor, view_block, caller_view) =
                            borrowed_view.expect("borrowed enum result has a view cell");
                        let caller_source = match parameters.get(source_parameter as usize) {
                            Some(Val::I32(pointer)) => *pointer as u32,
                            _ => {
                                return Err(WasmiError::new(
                                    "borrowed String result source is not an i32 descriptor",
                                ))
                            }
                        };
                        let callee_source = match target_parameters.get(source_parameter as usize) {
                            Some(Val::I32(pointer)) => *pointer as u32,
                            _ => {
                                return Err(WasmiError::new(
                                    "callee borrowed String source is not an i32 descriptor",
                                ))
                            }
                        };
                        let copied = {
                            let mut access = WasmiPackageAccess {
                                caller: &mut caller,
                            };
                            memobits_package_abi::copy_owned_value_with_aggregates(
                                &mut access,
                                memory,
                                descriptor,
                                caller_memory,
                                caller_reserve,
                                caller_release,
                                output,
                                &result_type,
                                &package_types,
                                &package_enums,
                            )
                            .map_err(|error| format!("caller result copy: {error}"))
                        };
                        let rehomed = if copied.is_ok() {
                            let mut access = WasmiPackageAccess {
                                caller: &mut caller,
                            };
                            memobits_package_abi::rehome_borrowed_string_enum_option_chain(
                                &mut access,
                                memory,
                                descriptor,
                                view_descriptor,
                                callee_source,
                                caller_memory,
                                output,
                                caller_view,
                                caller_source,
                                &package_enums,
                                module,
                                name,
                                variant_index,
                                field_index,
                                depth,
                            )
                        } else {
                            Ok(())
                        };
                        let cleanup = {
                            let mut access = WasmiPackageAccess {
                                caller: &mut caller,
                            };
                            memobits_package_abi::release_owned_value_with_aggregates(
                                &mut access,
                                memory,
                                descriptor,
                                release,
                                &result_type,
                                &package_types,
                                &package_enums,
                            )
                        };
                        release_package(&mut caller, release, block)?;
                        release_package(&mut caller, release, view_block)?;
                        release_borrowed_package_inputs(
                            &mut caller,
                            memory,
                            release,
                            &mut temporary_lists,
                            &package_types,
                            &package_enums,
                        )?;
                        copied.map_err(WasmiError::new)?;
                        rehomed.map_err(WasmiError::new)?;
                        cleanup.map_err(WasmiError::new)?;
                    }
                    ValueType::BorrowedStringOptionArray {
                        source_parameter,
                        depth,
                        length,
                    } => {
                        let (view_descriptor, view_block, caller_view) =
                            borrowed_view.expect("borrowed array result has a view cell");
                        let caller_source = match parameters.get(source_parameter as usize) {
                            Some(Val::I32(pointer)) => *pointer as u32,
                            _ => {
                                return Err(WasmiError::new(
                                    "borrowed String result source is not an i32 descriptor",
                                ))
                            }
                        };
                        let callee_source = match target_parameters.get(source_parameter as usize) {
                            Some(Val::I32(pointer)) => *pointer as u32,
                            _ => {
                                return Err(WasmiError::new(
                                    "callee borrowed String source is not an i32 descriptor",
                                ))
                            }
                        };
                        let rehomed = {
                            let mut access = WasmiPackageAccess {
                                caller: &mut caller,
                            };
                            memobits_package_abi::rehome_borrowed_string_option_array(
                                &mut access,
                                memory,
                                descriptor,
                                view_descriptor,
                                callee_source,
                                caller_memory,
                                output,
                                caller_view,
                                caller_source,
                                depth,
                                length,
                            )
                        };
                        release_package(&mut caller, release, block)?;
                        release_package(&mut caller, release, view_block)?;
                        release_borrowed_package_inputs(
                            &mut caller,
                            memory,
                            release,
                            &mut temporary_lists,
                            &package_types,
                            &package_enums,
                        )?;
                        rehomed.map_err(WasmiError::new)?;
                    }
                    ValueType::Record { .. } | ValueType::Enum { .. } | ValueType::Array { .. } => {
                        let copied = {
                            let mut access = WasmiPackageAccess {
                                caller: &mut caller,
                            };
                            memobits_package_abi::copy_owned_value_with_aggregates(
                                &mut access,
                                memory,
                                descriptor,
                                caller_memory,
                                caller_reserve,
                                caller_release,
                                output,
                                &result_type,
                                &package_types,
                                &package_enums,
                            )
                            .map_err(|error| format!("caller result copy: {error}"))
                        };
                        let cleanup = {
                            let mut access = WasmiPackageAccess {
                                caller: &mut caller,
                            };
                            memobits_package_abi::release_owned_value_with_aggregates(
                                &mut access,
                                memory,
                                descriptor,
                                release,
                                &result_type,
                                &package_types,
                                &package_enums,
                            )
                        };
                        release_package(&mut caller, release, block)?;
                        copied.map_err(WasmiError::new)?;
                        cleanup.map_err(WasmiError::new)?;
                    }
                    ty if ty.borrowed_string_option().is_some() => {
                        let (source_parameter, depth) = ty.borrowed_string_option().unwrap();
                        let (view_descriptor, view_block, caller_view) =
                            borrowed_view.expect("borrowed option has a view cell");
                        let caller_source = match parameters.get(source_parameter as usize) {
                            Some(Val::I32(pointer)) => *pointer as u32,
                            _ => {
                                return Err(WasmiError::new(
                                    "borrowed String result source is not an i32 descriptor",
                                ));
                            }
                        };
                        let callee_source = match target_parameters.get(source_parameter as usize) {
                            Some(Val::I32(pointer)) => *pointer as u32,
                            _ => {
                                return Err(WasmiError::new(
                                    "callee borrowed String source is not an i32 descriptor",
                                ));
                            }
                        };
                        let rehome = {
                            let mut access = WasmiPackageAccess {
                                caller: &mut caller,
                            };
                            memobits_package_abi::rehome_borrowed_string_option_chain(
                                &mut access,
                                memory,
                                descriptor,
                                view_descriptor,
                                callee_source,
                                caller_memory,
                                output,
                                caller_view,
                                caller_source,
                                depth,
                            )
                        };
                        release_package(&mut caller, release, block)?;
                        release_package(&mut caller, release, view_block)?;
                        release_borrowed_package_inputs(
                            &mut caller,
                            memory,
                            release,
                            &mut temporary_lists,
                            &package_types,
                            &package_enums,
                        )?;
                        rehome.map_err(WasmiError::new)?;
                    }
                    _ => unreachable!("only aggregate result types use the bridge"),
                }
            }
            Ok(())
        },
    ))
}

#[cfg(test)]
mod tests;
