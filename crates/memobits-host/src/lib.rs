//! Engine-independent host capabilities for Memobits runners.
pub mod console;
pub mod custom;
pub mod files;
pub mod http;
pub mod inputs;
pub mod samples;
pub mod wit;

/// Startup configuration shared by both engines.
#[derive(Clone, Default)]
pub struct Host {
    pub capabilities: Vec<HostCapability>,
    pub inputs: inputs::Inputs,
    pub samples: samples::Samples,
    pub custom: inputs::Access<custom::Registry>,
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
    ConsoleWriteError,
    ConsoleWriteByte,
    ConsoleWriteBytes,
    ConsoleFlush,
    ConsoleIsTerminal,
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

/// The native provider API evolves independently of the artifact codec.
pub const PROVIDER_VERSION: u16 = 1;

/// Immutable for the lifetime of a run. Only requested services may be linked.
#[derive(Debug, Clone, Copy)]
pub struct Grants {
    console: Option<bool>,
}

impl Grants {
    pub fn negotiate(
        version: u16,
        required: &[String],
        optional: &[String],
        allow_console: bool,
    ) -> Result<Self, String> {
        if version != PROVIDER_VERSION {
            return Err(format!("unsupported host provider version {version}"));
        }
        for name in required {
            if name != "console" || !allow_console {
                return Err(format!(
                    "missing required capability '{name}'; grant with --allow {name}"
                ));
            }
        }
        let requested = required
            .iter()
            .chain(optional)
            .any(|name| name == "console");
        Ok(Self {
            console: requested.then_some(allow_console),
        })
    }

    pub fn granted(&self, name: &str) -> bool {
        name == "console" && self.console == Some(true)
    }

    pub fn imports(&self) -> &'static [HostCapability] {
        match self.console {
            None => &[],
            Some(false) => &[HostCapability::ConsoleDenied],
            Some(true) => console::GRANTS,
        }
    }
}

#[cfg(test)]
mod provider_tests {
    use super::*;

    #[test]
    fn startup_intersects_requests_with_available_grants() {
        let console = ["console".into()];
        assert!(Grants::negotiate(2, &[], &console, true).is_err());
        assert!(Grants::negotiate(1, &console, &[], false).is_err());
        assert!(Grants::negotiate(1, &["unknown".into()], &[], true).is_err());
        let unused = Grants::negotiate(1, &[], &[], true).unwrap();
        assert!(!unused.granted("console"));
        assert!(unused.imports().is_empty());
        let denied = Grants::negotiate(1, &[], &console, false).unwrap();
        assert!(!denied.granted("console"));
        assert_eq!(denied.imports(), &[HostCapability::ConsoleDenied]);
        let allowed = Grants::negotiate(1, &[], &console, true).unwrap();
        assert!(allowed.granted("console"));
        assert!(!allowed.granted("unknown"));
        assert_eq!(allowed.imports(), console::GRANTS);
    }
}
