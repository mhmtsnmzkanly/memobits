//! Small, fuel-limited WebAssembly runner for zero-argument exports.
//! Bare Wasm exports use scalar results. Memobits application artifacts can
//! also carry a versioned adapter for compiler-known outcomes.
// Emission, lowering and ABI helpers carry their context explicitly (layout, frame,
// function, locals, ...). Bundling those into one-use parameter structs would
// add indirection without clarifying the code, so the lint is allowed here.
#![allow(clippy::too_many_arguments)]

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
    /// The guest ran out of its configured stack (`[build].stack_size`).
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
                "stack overflow: the program exhausted its stack; raise [build].stack_size or reduce recursion depth",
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
        let enabled = (import.module() == "memobits:console"
            && matches!(import.ty(), ExternType::Func(ty) if match import.name() {
                "write_i32" => capabilities.contains(&HostCapability::ConsoleWriteI32)
                    && ty.params() == [ValType::I32] && ty.results().is_empty(),
                "read_scalar" => capabilities.contains(&HostCapability::ConsoleReadScalar)
                    && ty.params().is_empty() && ty.results() == [ValType::I32],
                "write_scalar" => capabilities.contains(&HostCapability::ConsoleWriteScalar)
                    && ty.params() == [ValType::I32] && ty.results().is_empty(),
                "write_str" => capabilities.contains(&HostCapability::ConsoleWriteStr)
                    && ty.params() == [ValType::I32, ValType::I32] && ty.results().is_empty(),
                "read_line_len" => capabilities.contains(&HostCapability::ConsoleReadLine)
                    && ty.params().is_empty() && ty.results() == [ValType::I32],
                "read_line_copy" => capabilities.contains(&HostCapability::ConsoleReadLine)
                    && ty.params() == [ValType::I32, ValType::I32] && ty.results().is_empty(),
                "read_into" => capabilities.contains(&HostCapability::ConsoleReadInto)
                    && ty.params() == [ValType::I32, ValType::I32] && ty.results() == [ValType::I32],
                "read_line_into" => capabilities.contains(&HostCapability::ConsoleReadLineInto)
                    && ty.params() == [ValType::I32, ValType::I32] && ty.results() == [ValType::I32],
                _ => false,
            }))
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
                let block = match reserve_package(&mut caller, reserve, 12) {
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
                let block = match reserve_package(&mut caller, reserve, size) {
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
                let block = match reserve_package(&mut caller, reserve, size) {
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
                let block = match reserve_package(&mut caller, reserve, result_size) {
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
                    let view_block = match reserve_package(&mut caller, reserve, view_size) {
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

#[derive(Clone, Copy)]
struct StringDescriptor {
    address: u32,
    length: u32,
    allocation: u32,
}

fn read_string_descriptor(
    caller: &Caller<'_, ()>,
    memory: Memory,
    pointer: u32,
) -> Result<StringDescriptor, WasmiError> {
    let mut bytes = [0u8; 12];
    memory
        .read(caller, pointer as usize, &mut bytes)
        .map_err(|error| WasmiError::new(error.to_string()))?;
    let descriptor = StringDescriptor {
        address: u32::from_le_bytes(bytes[0..4].try_into().unwrap()),
        length: u32::from_le_bytes(bytes[4..8].try_into().unwrap()),
        allocation: u32::from_le_bytes(bytes[8..12].try_into().unwrap()),
    };
    validate_string_descriptor(caller, memory, descriptor)?;
    Ok(descriptor)
}

fn validate_string_descriptor(
    caller: &Caller<'_, ()>,
    memory: Memory,
    descriptor: StringDescriptor,
) -> Result<(), WasmiError> {
    let memory_size = memory.data_size(caller);
    let end = descriptor
        .address
        .checked_add(descriptor.length)
        .ok_or_else(|| WasmiError::new("String package value address overflow"))?;
    if end as usize > memory_size {
        return Err(WasmiError::new("String package value exceeds its memory"));
    }
    if descriptor.allocation != 0 {
        let expected_address = descriptor
            .allocation
            .checked_add(8)
            .ok_or_else(|| WasmiError::new("String package allocation address overflow"))?;
        let mut capacity = [0u8; 4];
        memory
            .read(caller, descriptor.allocation as usize, &mut capacity)
            .map_err(|error| WasmiError::new(error.to_string()))?;
        if !descriptor.allocation.is_multiple_of(4)
            || descriptor.address != expected_address
            || descriptor.length > u32::from_le_bytes(capacity)
        {
            return Err(WasmiError::new(
                "String package allocation metadata is invalid",
            ));
        }
    }
    Ok(())
}

fn read_package_bytes(
    caller: &Caller<'_, ()>,
    memory: Memory,
    address: u32,
    length: u32,
) -> Result<Vec<u8>, WasmiError> {
    if length as usize > memory.data_size(caller) {
        return Err(WasmiError::new("String package value exceeds its memory"));
    }
    if address
        .checked_add(length)
        .is_none_or(|end| end as usize > memory.data_size(caller))
    {
        return Err(WasmiError::new("String package value exceeds its memory"));
    }
    let mut bytes = Vec::new();
    bytes
        .try_reserve_exact(length as usize)
        .map_err(|error| WasmiError::new(error.to_string()))?;
    bytes.resize(length as usize, 0);
    memory
        .read(caller, address as usize, &mut bytes)
        .map_err(|error| WasmiError::new(error.to_string()))?;
    Ok(bytes)
}

fn reserve_package(
    caller: &mut Caller<'_, ()>,
    reserve: Func,
    length: u32,
) -> Result<u32, WasmiError> {
    let mut result = [Val::I32(0)];
    reserve.call(caller, &[Val::I32(length as i32)], &mut result)?;
    match result[0] {
        Val::I32(pointer) if pointer != 0 => Ok(pointer as u32),
        _ => Err(WasmiError::new("String package memory allocation failed")),
    }
}

fn release_package(
    caller: &mut Caller<'_, ()>,
    release: Func,
    block: u32,
) -> Result<(), WasmiError> {
    release.call(caller, &[Val::I32(block as i32)], &mut [])
}

fn release_pending_string_inputs(
    caller: &mut Caller<'_, ()>,
    release: Func,
    allocations: &[(u32, u32)],
) -> Result<(), WasmiError> {
    for &(data, cell) in allocations {
        release_package(caller, release, cell)?;
        release_package(caller, release, data)?;
    }
    Ok(())
}

fn copy_string_into_package(
    caller: &mut Caller<'_, ()>,
    caller_memory: Memory,
    source_pointer: u32,
    target_memory: Memory,
    target_reserve: Func,
    target_release: Func,
    caller_release: Func,
) -> Result<(u32, u32, u32), WasmiError> {
    let descriptor = read_string_descriptor(caller, caller_memory, source_pointer)?;
    let result = (|| {
        let bytes =
            read_package_bytes(caller, caller_memory, descriptor.address, descriptor.length)?;
        std::str::from_utf8(&bytes)
            .map_err(|_| WasmiError::new("String package argument is not valid UTF-8"))?;
        let data_block = reserve_package(caller, target_reserve, descriptor.length)?;
        let data_address = data_block
            .checked_add(8)
            .ok_or_else(|| WasmiError::new("String data address overflow"))?;
        if let Err(error) = target_memory.write(&mut *caller, data_address as usize, &bytes) {
            release_package(caller, target_release, data_block)?;
            return Err(WasmiError::new(error.to_string()));
        }
        let cell_block = match reserve_package(caller, target_reserve, 12) {
            Ok(block) => block,
            Err(error) => {
                release_package(caller, target_release, data_block)?;
                return Err(error);
            }
        };
        let cell = cell_block
            .checked_add(8)
            .ok_or_else(|| WasmiError::new("String descriptor address overflow"))?;
        let mut data_descriptor = [0u8; 12];
        data_descriptor[0..4].copy_from_slice(&data_address.to_le_bytes());
        data_descriptor[4..8].copy_from_slice(&descriptor.length.to_le_bytes());
        data_descriptor[8..12].copy_from_slice(&data_block.to_le_bytes());
        if let Err(error) = target_memory.write(&mut *caller, cell as usize, &data_descriptor) {
            release_package(caller, target_release, cell_block)?;
            release_package(caller, target_release, data_block)?;
            return Err(WasmiError::new(error.to_string()));
        }
        Ok((cell, data_block, cell_block))
    })();
    if descriptor.allocation != 0 {
        release_package(caller, caller_release, descriptor.allocation)?;
    }
    result
}

fn copy_string_result_to_caller(
    caller: &mut Caller<'_, ()>,
    target_memory: Memory,
    target_release: Func,
    descriptor_pointer: u32,
    descriptor_block: u32,
    caller_memory: Memory,
    caller_reserve: Func,
    caller_release: Func,
    output_pointer: u32,
) -> Result<(), WasmiError> {
    let descriptor = match read_string_descriptor(caller, target_memory, descriptor_pointer) {
        Ok(descriptor) => descriptor,
        Err(error) => {
            release_package(caller, target_release, descriptor_block)?;
            return Err(error);
        }
    };
    let result = (|| {
        let bytes =
            read_package_bytes(caller, target_memory, descriptor.address, descriptor.length)?;
        std::str::from_utf8(&bytes)
            .map_err(|_| WasmiError::new("String package result is not valid UTF-8"))?;
        let output_block = reserve_package(caller, caller_reserve, descriptor.length)?;
        let output_address = output_block
            .checked_add(8)
            .ok_or_else(|| WasmiError::new("String result address overflow"))?;
        if let Err(error) = caller_memory.write(&mut *caller, output_address as usize, &bytes) {
            release_package(caller, caller_release, output_block)?;
            return Err(WasmiError::new(error.to_string()));
        }
        let mut output_descriptor = [0u8; 12];
        output_descriptor[0..4].copy_from_slice(&output_address.to_le_bytes());
        output_descriptor[4..8].copy_from_slice(&descriptor.length.to_le_bytes());
        output_descriptor[8..12].copy_from_slice(&output_block.to_le_bytes());
        if let Err(error) =
            caller_memory.write(&mut *caller, output_pointer as usize, &output_descriptor)
        {
            release_package(caller, caller_release, output_block)?;
            return Err(WasmiError::new(error.to_string()));
        }
        Ok(())
    })();
    if descriptor.allocation != 0 {
        release_package(caller, target_release, descriptor.allocation)?;
    }
    release_package(caller, target_release, descriptor_block)?;
    result
}

struct WasmiPackageAccess<'a, 'b> {
    caller: &'a mut Caller<'b, ()>,
}

impl memobits_package_abi::GuestMemory for WasmiPackageAccess<'_, '_> {
    type Memory = Memory;
    type Allocator = Func;

    fn data_size(&self, memory: Memory) -> usize {
        memory.data_size(&*self.caller)
    }

    fn read(&mut self, memory: Memory, address: u32, bytes: &mut [u8]) -> Result<(), String> {
        memory
            .read(&*self.caller, address as usize, bytes)
            .map_err(|error| error.to_string())
    }

    fn write(&mut self, memory: Memory, address: u32, bytes: &[u8]) -> Result<(), String> {
        memory
            .write(&mut *self.caller, address as usize, bytes)
            .map_err(|error| error.to_string())
    }

    fn reserve(&mut self, _memory: Memory, reserve: Func, length: u32) -> Result<u32, String> {
        reserve_package(self.caller, reserve, length).map_err(|error| error.to_string())
    }

    fn release(&mut self, _memory: Memory, release: Func, block: u32) -> Result<(), String> {
        release_package(self.caller, release, block).map_err(|error| error.to_string())
    }
}

fn release_pending_list_inputs(
    caller: &mut Caller<'_, ()>,
    memory: Memory,
    release: Func,
    allocations: &mut Vec<(u32, u32, memobits_package_abi::ValueType, bool)>,
    package_types: &[memobits_package_abi::PackageType],
    package_enums: &[memobits_package_abi::PackageEnum],
) -> Result<(), WasmiError> {
    for (descriptor, block, ty, _) in allocations.drain(..) {
        if ty.is_owned_aggregate() {
            let mut access = WasmiPackageAccess { caller };
            let _ = memobits_package_abi::release_owned_value_with_aggregates(
                &mut access,
                memory,
                descriptor,
                release,
                &ty,
                package_types,
                package_enums,
            );
        }
        release_package(caller, release, block)?;
    }
    Ok(())
}

fn release_borrowed_package_inputs(
    caller: &mut Caller<'_, ()>,
    memory: Memory,
    release: Func,
    allocations: &mut Vec<(u32, u32, memobits_package_abi::ValueType, bool)>,
    package_types: &[memobits_package_abi::PackageType],
    package_enums: &[memobits_package_abi::PackageEnum],
) -> Result<(), WasmiError> {
    for (descriptor, block, ty, transferred) in allocations.drain(..) {
        let cleanup_error = if !transferred && ty.is_owned_aggregate() {
            let mut access = WasmiPackageAccess { caller };
            memobits_package_abi::release_owned_value_with_aggregates(
                &mut access,
                memory,
                descriptor,
                release,
                &ty,
                package_types,
                package_enums,
            )
            .err()
            .map(WasmiError::new)
        } else {
            None
        };
        let block_error = release_package(caller, release, block).err();
        if let Some(error) = cleanup_error {
            return Err(error);
        }
        if let Some(error) = block_error {
            return Err(error);
        }
    }
    Ok(())
}

fn console_import_enabled(import: &wasmi::ImportType<'_>, capabilities: &[HostCapability]) -> bool {
    import.module() == "memobits:console"
        && matches!(import.ty(), ExternType::Func(ty) if match import.name() {
            "write_i32" => capabilities.contains(&HostCapability::ConsoleWriteI32)
                && ty.params() == [ValType::I32] && ty.results().is_empty(),
            "read_scalar" => capabilities.contains(&HostCapability::ConsoleReadScalar)
                && ty.params().is_empty() && ty.results() == [ValType::I32],
            "write_scalar" => capabilities.contains(&HostCapability::ConsoleWriteScalar)
                && ty.params() == [ValType::I32] && ty.results().is_empty(),
            "write_str" => capabilities.contains(&HostCapability::ConsoleWriteStr)
                && ty.params() == [ValType::I32, ValType::I32] && ty.results().is_empty(),
            "read_line_len" => capabilities.contains(&HostCapability::ConsoleReadLine)
                && ty.params().is_empty() && ty.results() == [ValType::I32],
            "read_line_copy" => capabilities.contains(&HostCapability::ConsoleReadLine)
                && ty.params() == [ValType::I32, ValType::I32] && ty.results().is_empty(),
            "read_into" => capabilities.contains(&HostCapability::ConsoleReadInto)
                && ty.params() == [ValType::I32, ValType::I32] && ty.results() == [ValType::I32],
            "read_line_into" => capabilities.contains(&HostCapability::ConsoleReadLineInto)
                && ty.params() == [ValType::I32, ValType::I32] && ty.results() == [ValType::I32],
            _ => false,
        })
}

/// Interpret the trap record after a trap. Explicit checks trap with
/// `unreachable`; division sites record their code and let Wasm trap natively.
fn checked_trap(error: &WasmiError, record: i32, module: &[u8]) -> Option<RunError> {
    let record = record as u32;
    let (code, location) = ((record & 0xff) as u8, record >> 8);
    let reason = match (error.as_trap_code()?, code) {
        (TrapCode::UnreachableCodeReached, code) => TrapReason::from_explicit_code(code)?,
        (TrapCode::IntegerDivisionByZero, 5) => TrapReason::DivisionByZero,
        (TrapCode::IntegerDivisionByZero, 6) => TrapReason::RemainderByZero,
        (TrapCode::IntegerOverflow, 5) => TrapReason::DivisionOverflow,
        _ => return None,
    };
    // Without the location table (stripped, or built by an older compiler) the
    // record cannot be trusted to mean anything: keep the generic trap.
    let table = custom_section(module, TRAP_SECTION).and_then(TrapTable::decode)?;
    Some(RunError::Checked {
        reason,
        location: table.get(location).cloned(),
    })
}

fn classify_instantiation(error: WasmiError) -> RunError {
    if error.as_trap_code() == Some(TrapCode::OutOfFuel) {
        RunError::FuelExhausted
    } else if error.as_trap_code().is_some() {
        RunError::Trap(error.to_string())
    } else {
        RunError::Instantiate(error.to_string())
    }
}

fn classify_call(error: WasmiError) -> RunError {
    if error.as_trap_code() == Some(TrapCode::OutOfFuel) {
        RunError::FuelExhausted
    } else {
        RunError::Trap(error.to_string())
    }
}

#[cfg(test)]
mod tests {
    use super::{
        custom_section, run_with, with_trap_table, RunError, RunOptions, RunValue, SourceLocation,
        TrapReason, TrapTable, TRAP_SECTION,
    };
    use wasm_encoder::{
        BlockType, CodeSection, EntityType, ExportKind, ExportSection, Function, FunctionSection,
        ImportSection, Instruction, Module, StartSection, TypeSection, ValType,
    };

    fn run_with_fuel(bytes: &[u8], export: &str, fuel: u64) -> Result<RunValue, RunError> {
        run_with(bytes, export, &RunOptions { fuel: Some(fuel) })
    }

    pub(super) fn bundled_package_guest() -> Vec<u8> {
        let interface = memobits_package_abi::PackageInterface::new(
            memobits_package_abi::PackageIdentity {
                name: "codec".into(),
                version: Some("1".into()),
            },
            vec![memobits_package_abi::PackageExport {
                alias: "answer".into(),
                target: "api::answer".into(),
                signature: memobits_package_abi::FunctionSignature {
                    parameters: Vec::new(),
                    result: Some(memobits_package_abi::ValueType::I32),
                },
            }],
        )
        .unwrap();
        let mut dependency = Module::new();
        let mut types = TypeSection::new();
        types.ty().function([], [ValType::I32]);
        let mut functions = FunctionSection::new();
        functions.function(0);
        let mut exports = ExportSection::new();
        exports.export("answer", ExportKind::Func, 0);
        let mut body = Function::new([]);
        body.instruction(&Instruction::I32Const(42));
        body.instruction(&Instruction::End);
        let mut code = CodeSection::new();
        code.function(&body);
        dependency
            .section(&types)
            .section(&functions)
            .section(&exports)
            .section(&code);
        let dependency = interface.append_to_wasm(&dependency.finish()).unwrap();

        let mut root = Module::new();
        let mut types = TypeSection::new();
        types.ty().function([], [ValType::I32]);
        let mut imports = ImportSection::new();
        imports.import(
            "memobits:package:codec@1",
            "answer",
            EntityType::Function(0),
        );
        let mut functions = FunctionSection::new();
        functions.function(0);
        let mut exports = ExportSection::new();
        exports.export("main", ExportKind::Func, 1);
        let mut body = Function::new([]);
        body.instruction(&Instruction::Call(0));
        body.instruction(&Instruction::End);
        let mut code = CodeSection::new();
        code.function(&body);
        root.section(&types)
            .section(&imports)
            .section(&functions)
            .section(&exports)
            .section(&code);
        memobits_package_abi::append_bundled_dependency(
            &root.finish(),
            "memobits:package:codec@1",
            &["answer".into()],
            &dependency,
        )
        .unwrap()
    }

    #[test]
    fn bundled_binary_function_imports_run_through_wasmi() {
        assert_eq!(
            run_with(&bundled_package_guest(), "main", &RunOptions::default()),
            Ok(RunValue::I32(42))
        );
    }

    fn module(result: Option<(ValType, Instruction<'static>)>) -> Vec<u8> {
        let mut module = Module::new();
        let mut types = TypeSection::new();
        types.ty().function([], result.as_ref().map(|(ty, _)| *ty));
        module.section(&types);

        let mut functions = FunctionSection::new();
        functions.function(0);
        module.section(&functions);

        let mut exports = ExportSection::new();
        exports.export("entry", ExportKind::Func, 0);
        module.section(&exports);

        let mut code = CodeSection::new();
        let mut function = Function::new([]);
        if let Some((_, instruction)) = result {
            function.instruction(&instruction);
        }
        function.instruction(&Instruction::End);
        code.function(&function);
        module.section(&code);
        module.finish()
    }

    #[cfg(feature = "wasmtime")]
    #[test]
    fn engines_agree_on_scalar_unit_signature_and_fuel() {
        let options = RunOptions { fuel: Some(100) };
        for result in [
            None,
            Some((ValType::I32, Instruction::I32Const(42))),
            Some((ValType::I64, Instruction::I64Const(-7))),
            Some((ValType::F32, Instruction::F32Const(1.25.into()))),
            Some((ValType::F64, Instruction::F64Const(2.5.into()))),
        ] {
            let bytes = module(result);
            assert_eq!(
                super::exec_with_capabilities(&bytes, "entry", &options, &[]),
                run_with(&bytes, "entry", &options)
            );
        }
        let mut bytes = Module::new();
        let mut types = TypeSection::new();
        types.ty().function([], []);
        let mut functions = FunctionSection::new();
        functions.function(0);
        let mut exports = ExportSection::new();
        exports.export("entry", ExportKind::Func, 0);
        let mut function = Function::new([]);
        function.instruction(&Instruction::Loop(BlockType::Empty));
        function.instruction(&Instruction::Br(0));
        function.instruction(&Instruction::End);
        function.instruction(&Instruction::End);
        let mut code = CodeSection::new();
        code.function(&function);
        bytes
            .section(&types)
            .section(&functions)
            .section(&exports)
            .section(&code);
        let bytes = bytes.finish();
        assert_eq!(
            run_with(&bytes, "entry", &options),
            Err(RunError::FuelExhausted)
        );
        assert_eq!(
            super::exec_with_capabilities(&bytes, "entry", &options, &[]),
            Err(RunError::FuelExhausted)
        );
    }

    #[test]
    fn returns_supported_scalar_values_and_unit() {
        assert_eq!(
            run_with_fuel(
                &module(Some((ValType::I32, Instruction::I32Const(42)))),
                "entry",
                100
            ),
            Ok(RunValue::I32(42))
        );
        assert_eq!(
            run_with_fuel(
                &module(Some((ValType::I64, Instruction::I64Const(-7)))),
                "entry",
                100
            ),
            Ok(RunValue::I64(-7))
        );
        assert_eq!(
            run_with_fuel(
                &module(Some((ValType::F32, Instruction::F32Const(1.25.into())))),
                "entry",
                100
            ),
            Ok(RunValue::F32(1.25))
        );
        assert_eq!(
            run_with_fuel(
                &module(Some((ValType::F64, Instruction::F64Const(2.5.into())))),
                "entry",
                100
            ),
            Ok(RunValue::F64(2.5))
        );
        assert_eq!(
            run_with_fuel(&module(None), "entry", 100),
            Ok(RunValue::Unit)
        );
    }

    #[test]
    fn reports_invalid_module_and_missing_export() {
        assert!(matches!(
            run_with_fuel(b"bad", "entry", 100),
            Err(RunError::Validate(_))
        ));
        assert!(matches!(
            run_with_fuel(&module(None), "missing", 100),
            Err(RunError::MissingExport(_))
        ));
    }

    #[cfg(feature = "wasmtime")]
    #[test]
    fn engines_reject_mismatched_host_import_and_parameterized_entry() {
        let mut module = Module::new();
        let mut types = TypeSection::new();
        types.ty().function([ValType::I64], []);
        let mut imports = ImportSection::new();
        imports.import("memobits:console", "write_i32", EntityType::Function(0));
        module.section(&types).section(&imports);
        let bytes = module.finish();
        let capability = [super::HostCapability::ConsoleWriteI32];
        let options = RunOptions::default();
        assert_eq!(
            super::run_with_capabilities(&bytes, "entry", &options, &capability),
            super::exec_with_capabilities(&bytes, "entry", &options, &capability)
        );
        let mut module = Module::new();
        let mut types = TypeSection::new();
        types.ty().function([ValType::I32], []);
        let mut functions = FunctionSection::new();
        functions.function(0);
        let mut exports = ExportSection::new();
        exports.export("entry", ExportKind::Func, 0);
        let mut code = CodeSection::new();
        let mut function = Function::new([]);
        function.instruction(&Instruction::End);
        code.function(&function);
        module
            .section(&types)
            .section(&functions)
            .section(&exports)
            .section(&code);
        let bytes = module.finish();
        assert_eq!(
            super::run_with_capabilities(&bytes, "entry", &options, &[]),
            super::exec_with_capabilities(&bytes, "entry", &options, &[])
        );
    }

    #[test]
    fn rejects_imports_with_their_names() {
        let mut module = Module::new();
        let mut types = TypeSection::new();
        types.ty().function([], []);
        module.section(&types);
        let mut imports = ImportSection::new();
        imports.import("env", "host_call", EntityType::Function(0));
        module.section(&imports);

        assert_eq!(
            run_with_fuel(&module.finish(), "entry", 100),
            Err(RunError::UnsupportedImport {
                module: "env".into(),
                name: "host_call".into()
            })
        );
    }

    #[test]
    fn rejects_nonzero_parameter_exports_before_calling() {
        let mut module = Module::new();
        let mut types = TypeSection::new();
        types.ty().function([ValType::I32], []);
        module.section(&types);
        let mut functions = FunctionSection::new();
        functions.function(0);
        module.section(&functions);
        let mut exports = ExportSection::new();
        exports.export("entry", ExportKind::Func, 0);
        module.section(&exports);
        let mut code = CodeSection::new();
        let mut function = Function::new([]);
        function.instruction(&Instruction::End);
        code.function(&function);
        module.section(&code);

        assert!(matches!(
            run_with_fuel(&module.finish(), "entry", 100),
            Err(RunError::Signature(_))
        ));
    }

    #[test]
    fn reports_guest_traps_and_fuel_exhaustion() {
        let trap = module(Some((ValType::I32, Instruction::Unreachable)));
        assert!(matches!(
            run_with_fuel(&trap, "entry", 100),
            Err(RunError::Trap(_))
        ));

        let mut infinite_loop = Module::new();
        let mut types = TypeSection::new();
        types.ty().function([], []);
        infinite_loop.section(&types);
        let mut functions = FunctionSection::new();
        functions.function(0);
        infinite_loop.section(&functions);
        let mut exports = ExportSection::new();
        exports.export("entry", ExportKind::Func, 0);
        infinite_loop.section(&exports);
        let mut code = CodeSection::new();
        let mut function = Function::new([]);
        function.instruction(&Instruction::Loop(BlockType::Empty));
        function.instruction(&Instruction::Br(0));
        function.instruction(&Instruction::End);
        function.instruction(&Instruction::End);
        code.function(&function);
        infinite_loop.section(&code);
        let infinite_loop = infinite_loop.finish();
        assert_eq!(
            run_with_fuel(&infinite_loop, "entry", 100),
            Err(RunError::FuelExhausted)
        );
    }

    #[test]
    fn unlimited_runs_are_unmetered_while_fuel_limits_apply() {
        let mut module = Module::new();
        let mut types = TypeSection::new();
        types.ty().function([], [ValType::I32]);
        module.section(&types);
        let mut functions = FunctionSection::new();
        functions.function(0);
        module.section(&functions);
        let mut exports = ExportSection::new();
        exports.export("entry", ExportKind::Func, 0);
        module.section(&exports);
        let limit = 100_000;
        let mut code = CodeSection::new();
        let mut function = Function::new([(1, ValType::I32)]);
        function.instruction(&Instruction::Loop(BlockType::Empty));
        function.instruction(&Instruction::LocalGet(0));
        function.instruction(&Instruction::I32Const(1));
        function.instruction(&Instruction::I32Add);
        function.instruction(&Instruction::LocalTee(0));
        function.instruction(&Instruction::I32Const(limit));
        function.instruction(&Instruction::I32LtS);
        function.instruction(&Instruction::BrIf(0));
        function.instruction(&Instruction::End);
        function.instruction(&Instruction::LocalGet(0));
        function.instruction(&Instruction::End);
        code.function(&function);
        module.section(&code);
        let bytes = module.finish();

        assert_eq!(
            run_with(&bytes, "entry", &RunOptions { fuel: None }),
            Ok(RunValue::I32(limit))
        );
        assert_eq!(
            run_with(&bytes, "entry", &RunOptions { fuel: Some(1000) }),
            Err(RunError::FuelExhausted)
        );
        assert_eq!(
            run_with(
                &bytes,
                "entry",
                &RunOptions {
                    fuel: Some(10_000_000)
                }
            ),
            Ok(RunValue::I32(limit))
        );
    }

    #[test]
    fn classifies_start_function_traps() {
        let mut module = Module::new();
        let mut types = TypeSection::new();
        types.ty().function([], []);
        module.section(&types);
        let mut functions = FunctionSection::new();
        functions.function(0);
        module.section(&functions);
        let mut exports = ExportSection::new();
        exports.export("entry", ExportKind::Func, 0);
        module.section(&exports);
        module.section(&StartSection { function_index: 0 });
        let mut code = CodeSection::new();
        let mut function = Function::new([]);
        function.instruction(&Instruction::Unreachable);
        function.instruction(&Instruction::End);
        code.function(&function);
        module.section(&code);

        assert!(matches!(
            run_with_fuel(&module.finish(), "entry", 100),
            Err(RunError::Trap(_))
        ));
    }

    #[test]
    fn flagged_unreachable_traps_report_stack_overflow() {
        use wasm_encoder::{ConstExpr, GlobalSection, GlobalType};
        for (flag, overflow) in [(1, true), (0, false)] {
            let mut module = Module::new();
            let mut types = TypeSection::new();
            types.ty().function([], []);
            module.section(&types);
            let mut functions = FunctionSection::new();
            functions.function(0);
            module.section(&functions);
            let mut globals = GlobalSection::new();
            globals.global(
                GlobalType {
                    val_type: ValType::I32,
                    mutable: true,
                    shared: false,
                },
                &ConstExpr::i32_const(flag),
            );
            module.section(&globals);
            let mut exports = ExportSection::new();
            exports.export("entry", ExportKind::Func, 0);
            exports.export("__mb_stack_overflow", ExportKind::Global, 0);
            module.section(&exports);
            let mut code = CodeSection::new();
            let mut function = Function::new([]);
            function.instruction(&Instruction::Unreachable);
            function.instruction(&Instruction::End);
            code.function(&function);
            module.section(&code);
            let result = run_with_fuel(&module.finish(), "entry", 1000);
            if overflow {
                assert_eq!(result, Err(RunError::StackOverflow));
            } else {
                assert!(matches!(result, Err(RunError::Trap(_))));
            }
        }
    }

    /// A module whose `entry` stores `record` into the exported `__mb_trap`
    /// global and then runs `body`.
    fn trapping_module(record: i32, body: &[Instruction<'static>]) -> Vec<u8> {
        use wasm_encoder::{ConstExpr, GlobalSection, GlobalType};
        let mut module = Module::new();
        let mut types = TypeSection::new();
        types.ty().function([], []);
        module.section(&types);
        let mut functions = FunctionSection::new();
        functions.function(0);
        module.section(&functions);
        let mut globals = GlobalSection::new();
        globals.global(
            GlobalType {
                val_type: ValType::I32,
                mutable: true,
                shared: false,
            },
            &ConstExpr::i32_const(0),
        );
        module.section(&globals);
        let mut exports = ExportSection::new();
        exports.export("entry", ExportKind::Func, 0);
        exports.export("__mb_trap", ExportKind::Global, 0);
        module.section(&exports);
        let mut code = CodeSection::new();
        let mut function = Function::new([]);
        function.instruction(&Instruction::I32Const(record));
        function.instruction(&Instruction::GlobalSet(0));
        for instruction in body {
            function.instruction(instruction);
        }
        function.instruction(&Instruction::End);
        code.function(&function);
        module.section(&code);
        module.finish()
    }

    fn table() -> TrapTable {
        TrapTable {
            locations: vec![SourceLocation {
                file: "src/app.mb".into(),
                line: 3,
                column: 7,
                width: 5,
                text: "let x := a[9];".into(),
            }],
        }
    }

    #[test]
    fn trap_table_round_trips_through_a_custom_section() {
        let module = with_trap_table(&trapping_module(0, &[]), &table());
        let payload = custom_section(&module, TRAP_SECTION).unwrap();
        assert_eq!(TrapTable::decode(payload), Some(table()));
        assert_eq!(custom_section(&module, "other"), None);
        wasmi::Module::new(&wasmi::Engine::default(), &module[..]).unwrap();
        assert_eq!(TrapTable::decode(b"nonsense"), None);
        assert_eq!(table().get(0), None);
        assert_eq!(table().get(2), None);
    }

    #[test]
    fn explicit_checked_traps_report_reason_and_location() {
        let module = with_trap_table(
            &trapping_module((1 << 8) | 8, &[Instruction::Unreachable]),
            &table(),
        );
        let error = run_with_fuel(&module, "entry", 1000).unwrap_err();
        assert_eq!(
            error,
            RunError::Checked {
                reason: TrapReason::IndexOutOfBounds,
                location: table().get(1).cloned(),
            }
        );
        assert_eq!(
            error.to_string(),
            "array index out of bounds at src/app.mb:3:7"
        );
        // The same record without a table keeps the generic trap.
        assert!(matches!(
            run_with_fuel(
                &trapping_module((1 << 8) | 8, &[Instruction::Unreachable]),
                "entry",
                1000
            ),
            Err(RunError::Trap(_))
        ));
        // An unknown code is not a checked trap.
        let unknown = with_trap_table(&trapping_module(99, &[Instruction::Unreachable]), &table());
        assert!(matches!(
            run_with_fuel(&unknown, "entry", 1000),
            Err(RunError::Trap(_))
        ));
    }

    #[test]
    fn native_division_traps_are_refined_by_the_recorded_site() {
        let divide_by_zero = [
            Instruction::I32Const(1),
            Instruction::I32Const(0),
            Instruction::I32DivS,
            Instruction::Drop,
        ];
        let overflow = [
            Instruction::I32Const(i32::MIN),
            Instruction::I32Const(-1),
            Instruction::I32DivS,
            Instruction::Drop,
        ];
        for (record, body, reason) in [
            ((1 << 8) | 5, &divide_by_zero, TrapReason::DivisionByZero),
            ((1 << 8) | 6, &divide_by_zero, TrapReason::RemainderByZero),
            ((1 << 8) | 5, &overflow, TrapReason::DivisionOverflow),
        ] {
            let module = with_trap_table(&trapping_module(record, body), &table());
            let Err(RunError::Checked {
                reason: found,
                location,
            }) = run_with_fuel(&module, "entry", 1000)
            else {
                panic!("expected a checked trap");
            };
            assert_eq!(found, reason);
            assert_eq!(location, table().get(1).cloned());
        }
        // A division code left over from a successful division must not label
        // an unrelated `unreachable`.
        let stale = with_trap_table(
            &trapping_module((1 << 8) | 5, &[Instruction::Unreachable]),
            &table(),
        );
        assert!(matches!(
            run_with_fuel(&stale, "entry", 1000),
            Err(RunError::Trap(_))
        ));
    }

    fn write_str_module(
        export_memory: bool,
        data_bytes: Option<(u32, &[u8])>,
        ptr: i32,
        len: i32,
    ) -> Vec<u8> {
        let mut module = Module::new();
        let mut types = TypeSection::new();
        types.ty().function([ValType::I32, ValType::I32], []);
        types.ty().function([], []);
        let mut imports = ImportSection::new();
        imports.import("memobits:console", "write_str", EntityType::Function(0));
        let mut functions = FunctionSection::new();
        functions.function(1);
        let mut memories = wasm_encoder::MemorySection::new();
        memories.memory(wasm_encoder::MemoryType {
            minimum: 1,
            maximum: Some(1),
            memory64: false,
            shared: false,
            page_size_log2: None,
        });
        let mut exports = ExportSection::new();
        exports.export("entry", ExportKind::Func, 1);
        if export_memory {
            exports.export(super::entry_abi::MEMORY_EXPORT, ExportKind::Memory, 0);
        }
        let mut code = CodeSection::new();
        let mut body = Function::new([]);
        body.instruction(&Instruction::I32Const(ptr));
        body.instruction(&Instruction::I32Const(len));
        body.instruction(&Instruction::Call(0));
        body.instruction(&Instruction::End);
        code.function(&body);
        module
            .section(&types)
            .section(&imports)
            .section(&functions)
            .section(&memories)
            .section(&exports)
            .section(&code);
        if let Some((offset, bytes)) = data_bytes {
            let mut data = wasm_encoder::DataSection::new();
            data.active(
                0,
                &wasm_encoder::ConstExpr::i32_const(offset as i32),
                bytes.to_vec(),
            );
            module.section(&data);
        }
        module.finish()
    }

    #[test]
    fn read_line_copy_checks_pending_line_length_and_bounds() {
        use super::{console_line_copy, PENDING_LINE};
        // The pending slot is process-wide, so all cases share one test.
        let mut memory = [0u8; 16];
        *PENDING_LINE.lock().unwrap() = None;
        let missing = console_line_copy(&mut memory, 0, 0).unwrap_err();
        assert!(missing.to_string().contains("without a pending line"));

        *PENDING_LINE.lock().unwrap() = Some(b"abc".to_vec());
        let mismatch = console_line_copy(&mut memory, 0, 2).unwrap_err();
        assert!(mismatch.to_string().contains("length mismatch"));
        // A failed copy consumes the line; the guest must ask again.
        assert!(PENDING_LINE.lock().unwrap().is_none());

        *PENDING_LINE.lock().unwrap() = Some(b"abc".to_vec());
        let oob = console_line_copy(&mut memory, 15, 3).unwrap_err();
        assert!(oob.to_string().contains("out of bounds"));

        *PENDING_LINE.lock().unwrap() = Some(b"abc".to_vec());
        let overflow = console_line_copy(&mut memory, -1, 3).unwrap_err();
        assert!(overflow.to_string().contains("out of bounds"));

        *PENDING_LINE.lock().unwrap() = Some("é".as_bytes().to_vec());
        console_line_copy(&mut memory, 4, 2).unwrap();
        assert_eq!(&memory[4..6], "é".as_bytes());
    }

    #[test]
    fn guest_range_checks_bounds_and_overflow() {
        use super::guest_range;
        let mut memory = [0u8; 16];
        assert_eq!(guest_range(&mut memory, 4, 8, "read_into").unwrap(), 4..12);
        assert_eq!(
            guest_range(&mut memory, 16, 0, "read_into").unwrap(),
            16..16
        );
        let past = guest_range(&mut memory, 9, 8, "read_into").unwrap_err();
        assert!(past.to_string().contains("out of bounds"));
        // A negative pointer is the unsigned address 0xFFFF_FFFF, far outside memory.
        let high = guest_range(&mut memory, -1, 8, "read_line_into").unwrap_err();
        assert!(high.to_string().contains("out of bounds"));
    }

    #[test]
    fn write_str_traps_on_oob_overflow_invalid_utf8_and_missing_memory() {
        let capabilities = [super::HostCapability::ConsoleWriteStr];
        let options = RunOptions::default();

        // Out-of-bounds range (memory is 1 page = 65536 bytes).
        let oob = write_str_module(true, None, 65530, 16);
        assert!(matches!(
            super::run_with_capabilities(&oob, "entry", &options, &capabilities),
            Err(RunError::Trap(ref msg)) if msg.contains("out of bounds")
        ));
        #[cfg(feature = "wasmtime")]
        assert!(matches!(
            super::exec_with_capabilities(&oob, "entry", &options, &capabilities),
            Err(RunError::Trap(ref msg)) if msg.contains("out of bounds")
        ));

        // Pointer + length overflow.
        let overflow = write_str_module(true, None, -1, 1);
        assert!(matches!(
            super::run_with_capabilities(&overflow, "entry", &options, &capabilities),
            Err(RunError::Trap(ref msg)) if msg.contains("overflow")
        ));
        #[cfg(feature = "wasmtime")]
        assert!(matches!(
            super::exec_with_capabilities(&overflow, "entry", &options, &capabilities),
            Err(RunError::Trap(ref msg)) if msg.contains("overflow")
        ));

        // Invalid UTF-8 bytes in linear memory.
        let invalid_utf8 = write_str_module(true, Some((16, &[0xff, 0xfe])), 16, 2);
        assert!(matches!(
            super::run_with_capabilities(&invalid_utf8, "entry", &options, &capabilities),
            Err(RunError::Trap(ref msg)) if msg.contains("invalid UTF-8")
        ));
        #[cfg(feature = "wasmtime")]
        assert!(matches!(
            super::exec_with_capabilities(&invalid_utf8, "entry", &options, &capabilities),
            Err(RunError::Trap(ref msg)) if msg.contains("invalid UTF-8")
        ));

        // Missing exported linear memory.
        let no_memory = write_str_module(false, None, 0, 0);
        assert!(matches!(
            super::run_with_capabilities(&no_memory, "entry", &options, &capabilities),
            Err(RunError::Trap(ref msg)) if msg.contains("exported linear memory")
        ));
        #[cfg(feature = "wasmtime")]
        assert!(matches!(
            super::exec_with_capabilities(&no_memory, "entry", &options, &capabilities),
            Err(RunError::Trap(ref msg)) if msg.contains("exported linear memory")
        ));

        // Empty slice at offset 0 succeeds without writing anything.
        let empty = write_str_module(true, None, 0, 0);
        assert_eq!(
            super::run_with_capabilities(&empty, "entry", &options, &capabilities),
            Ok(RunValue::Unit)
        );
        #[cfg(feature = "wasmtime")]
        assert_eq!(
            super::exec_with_capabilities(&empty, "entry", &options, &capabilities),
            Ok(RunValue::Unit)
        );

        // Capability not granted -> UnsupportedImport before execution.
        assert_eq!(
            super::run_with_capabilities(&empty, "entry", &options, &[]),
            Err(RunError::UnsupportedImport {
                module: "memobits:console".into(),
                name: "write_str".into(),
            })
        );
        #[cfg(feature = "wasmtime")]
        assert_eq!(
            super::exec_with_capabilities(&empty, "entry", &options, &[]),
            Err(RunError::UnsupportedImport {
                module: "memobits:console".into(),
                name: "write_str".into(),
            })
        );
    }
}
