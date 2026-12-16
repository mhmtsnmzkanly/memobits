//! Engine-independent host capabilities for Memobits runners.
pub mod console;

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
    /// reserves the storage between the two calls, so the host never allocates guest memory.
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
