//! Native console provider. Each execution owns its pending line.
use crate::HostCapability;
use std::io::{BufRead, IsTerminal, Read, Write};

pub const MODULE: &str = "memobits:console";

/// Capabilities enabled together by the runner's console grant.
pub const GRANTS: &[HostCapability] = {
    use HostCapability::*;
    &[
        ConsoleGranted,
        ConsoleWriteI32,
        ConsoleReadScalar,
        ConsoleWriteScalar,
        ConsoleWriteStr,
        ConsoleWriteError,
        ConsoleWriteByte,
        ConsoleWriteBytes,
        ConsoleFlush,
        ConsoleIsTerminal,
        ConsoleReadLine,
        ConsoleReadInto,
        ConsoleReadLineInto,
    ]
};

/// Physical console imports use only i32 slots in core Wasm. Engine adapters
/// reject other slot types before asking this provider to validate arity.
pub fn accepts_import(
    grants: &[HostCapability],
    name: &str,
    params: usize,
    results: usize,
) -> bool {
    use HostCapability::*;
    let capability = match (name, params, results) {
        ("console_granted", 0, 1) => ConsoleGranted,
        ("write_i32", 1, 0) => ConsoleWriteI32,
        ("read_scalar", 0, 1) => ConsoleReadScalar,
        ("write_scalar", 1, 0) => ConsoleWriteScalar,
        ("write_str", 2, 0) => ConsoleWriteStr,
        ("write_error", 2, 0) => ConsoleWriteError,
        ("write_byte", 1, 0) => ConsoleWriteByte,
        ("write_bytes", 2, 1) => ConsoleWriteBytes,
        ("flush", 1, 0) => ConsoleFlush,
        ("is_terminal", 1, 1) => ConsoleIsTerminal,
        ("read_line_len", 0, 1) | ("read_line_copy", 2, 0) => ConsoleReadLine,
        ("read_into", 2, 1) => ConsoleReadInto,
        ("read_line_into", 2, 1) => ConsoleReadLineInto,
        _ => return false,
    };
    // A denied console links only the query and trapping stubs.
    grants.contains(&capability) || grants.contains(&ConsoleDenied)
}

pub fn write_i32(value: i32) {
    let _ = writeln!(std::io::stdout().lock(), "Host i32: {value}");
}

/// Sentinel outside Unicode's scalar-value range, used to report EOF.
pub const CONSOLE_EOF_SCALAR: u32 = 0x11_0000;

pub fn read_scalar() -> std::io::Result<u32> {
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

pub fn write_scalar(value: u32) -> std::io::Result<()> {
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

pub fn write_str(memory: &[u8], ptr: i32, len: i32) -> std::io::Result<()> {
    write_text(std::io::stdout().lock(), memory, ptr, len, "write_str")
}

pub fn write_error(memory: &[u8], ptr: i32, len: i32) -> std::io::Result<()> {
    write_text(std::io::stderr().lock(), memory, ptr, len, "write_error")
}

fn output_slice<'a>(memory: &'a [u8], ptr: i32, len: i32, name: &str) -> std::io::Result<&'a [u8]> {
    // Preserve the wasm32 address boundary on wider hosts.
    let start = ptr as u32;
    let end = start
        .checked_add(len as u32)
        .ok_or_else(|| invalid_line(&format!("memobits:console.{name} pointer overflow")))?;
    memory
        .get(start as usize..end as usize)
        .ok_or_else(|| invalid_line(&format!("memobits:console.{name} range out of bounds")))
}

fn write_text(
    mut output: impl Write,
    memory: &[u8],
    ptr: i32,
    len: i32,
    name: &str,
) -> std::io::Result<()> {
    let bytes = output_slice(memory, ptr, len, name)?;
    std::str::from_utf8(bytes).map_err(|_| {
        std::io::Error::new(
            std::io::ErrorKind::InvalidInput,
            format!("invalid UTF-8 string passed to memobits:console.{name}"),
        )
    })?;
    output.write_all(bytes)?;
    output.flush()
}

pub fn write_bytes(memory: &[u8], ptr: i32, len: i32) -> std::io::Result<i32> {
    let bytes = output_slice(memory, ptr, len, "write_bytes")?;
    std::io::stdout().lock().write_all(bytes)?;
    Ok(len)
}

pub fn write_byte(value: u32) -> std::io::Result<()> {
    let byte = u8::try_from(value).map_err(|_| invalid_line("write_byte expects 0..=255"))?;
    std::io::stdout().lock().write_all(&[byte])
}

pub fn flush(stream: u32) -> std::io::Result<()> {
    match stream {
        1 => std::io::stdout().lock().flush(),
        2 => std::io::stderr().lock().flush(),
        _ => Err(invalid_line("flush expects stdout (1) or stderr (2)")),
    }
}

pub fn is_terminal(stream: u32) -> std::io::Result<i32> {
    Ok(i32::from(match stream {
        0 => std::io::stdin().is_terminal(),
        1 => std::io::stdout().is_terminal(),
        2 => std::io::stderr().is_terminal(),
        _ => {
            return Err(invalid_line(
                "is_terminal expects stdin (0), stdout (1) or stderr (2)",
            ))
        }
    }))
}

/// Line read by `read_line_len` and not yet delivered by `read_line_copy`.
#[derive(Default)]
pub struct PendingLine(std::sync::Mutex<Option<Vec<u8>>>);

fn invalid_line(message: &str) -> std::io::Error {
    std::io::Error::new(std::io::ErrorKind::InvalidData, message.to_owned())
}

impl PendingLine {
    /// Read one line from standard input and keep it pending. Returns its byte
    /// length without the line ending, or -1 at EOF. Shares stdin's buffer with
    /// `read_scalar`, so the two can be mixed.
    pub fn read(&self) -> std::io::Result<i32> {
        self.read_from(std::io::stdin().lock())
    }

    fn read_from(&self, mut input: impl BufRead) -> std::io::Result<i32> {
        // A failed replacement must not leave an earlier line available.
        *self.0.lock().expect("pending line lock") = None;
        let Some(line) = collect_line(&mut input, i32::MAX as usize)? else {
            return Ok(-1);
        };
        if std::str::from_utf8(&line).is_err() {
            return Err(invalid_line("invalid UTF-8 on standard input"));
        }
        let length = i32::try_from(line.len())
            .map_err(|_| invalid_line("standard input line is too long"))?;
        *self.0.lock().expect("pending line lock") = Some(line);
        Ok(length)
    }

    /// Copy the pending line into guest memory at `ptr`; `len` must equal the
    /// length reported by [Self::read].
    pub fn copy(&self, memory: &mut [u8], ptr: i32, len: i32) -> std::io::Result<()> {
        let line = self
            .0
            .lock()
            .expect("pending line lock")
            .take()
            .ok_or_else(|| {
                invalid_line("memobits:console.read_line_copy without a pending line")
            })?;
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
}

fn guest_range(
    memory: &[u8],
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
pub fn read_into(memory: &mut [u8], ptr: i32, len: i32) -> std::io::Result<i32> {
    let range = guest_range(memory, ptr, len, "read_into")?;
    let count = std::io::stdin().lock().read(&mut memory[range])?;
    Ok(count as i32)
}

/// One stdin line, without its ending, into guest memory. Returns the byte
/// count or -1 at EOF; a line that does not fit is an error.
pub fn read_line_into(memory: &mut [u8], ptr: i32, len: i32) -> std::io::Result<i32> {
    let range = guest_range(memory, ptr, len, "read_line_into")?;
    read_buffered_line(&mut memory[range], std::io::stdin().lock())
}

// Search a temporary slice cursor with the standard buffered delimiter
// scanner. The actual reader advances only after checking the length.
fn newline_offset(bytes: &[u8]) -> Option<usize> {
    let mut cursor = bytes;
    let count = cursor
        .skip_until(b'\n')
        .expect("reading a slice cannot fail");
    count.checked_sub(1).filter(|&last| bytes[last] == b'\n')
}

fn line_too_long() -> std::io::Error {
    invalid_line("memobits:console.read_line_into line is longer than the buffer")
}

// Accumulate only fragmented lines or lines that must outlive this call.
// One extra byte allows a CR split from its LF across two input chunks.
fn collect_line(input: &mut impl BufRead, limit: usize) -> std::io::Result<Option<Vec<u8>>> {
    let mut line = Vec::new();
    loop {
        let chunk = match input.fill_buf() {
            Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
            result => result?,
        };
        if chunk.is_empty() {
            if line.len() > limit {
                return Err(line_too_long());
            }
            return Ok((!line.is_empty()).then_some(line));
        }
        let newline = newline_offset(chunk);
        let n = newline.unwrap_or(chunk.len());
        if n > limit + 1 - line.len() {
            input.consume(n + usize::from(newline.is_some()));
            if newline.is_none() {
                input.skip_until(b'\n')?;
            }
            return Err(line_too_long());
        }
        line.try_reserve(n).map_err(std::io::Error::other)?;
        line.extend_from_slice(&chunk[..n]);
        input.consume(n + usize::from(newline.is_some()));
        if newline.is_some() {
            if line.last() == Some(&b'\r') {
                line.pop();
            }
            if line.len() > limit {
                return Err(line_too_long());
            }
            return Ok(Some(line));
        }
    }
}

fn read_buffered_line(target: &mut [u8], mut input: impl BufRead) -> std::io::Result<i32> {
    let limit = target.len().min(i32::MAX as usize);
    // A complete buffered line can be validated before the only guest
    // write. Never retain a reference across consume or another fill.
    let buffered = match input.fill_buf() {
        Ok([]) => return Ok(-1),
        Err(e) if e.kind() == std::io::ErrorKind::Interrupted => None,
        result => Some(result?),
    };
    if let Some(chunk) = buffered {
        if let Some(n) = newline_offset(chunk) {
            let line = chunk[..n].strip_suffix(b"\r").unwrap_or(&chunk[..n]);
            let len = line.len();
            if len <= limit {
                target[..len].copy_from_slice(line);
            }
            input.consume(n + 1);
            return if len <= limit {
                Ok(len as i32)
            } else {
                Err(line_too_long())
            };
        }
    }
    let Some(line) = collect_line(&mut input, limit)? else {
        return Ok(-1);
    };
    target[..line.len()].copy_from_slice(&line);
    Ok(line.len() as i32)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn first_eof_does_not_read_again() {
        #[derive(Default)]
        struct Eof(usize);
        impl Read for Eof {
            fn read(&mut self, _: &mut [u8]) -> std::io::Result<usize> {
                self.0 += 1;
                Ok(0)
            }
        }
        let mut input = Eof::default();
        let mut target = [7];
        assert_eq!(
            read_buffered_line(&mut target, std::io::BufReader::new(&mut input)).unwrap(),
            -1
        );
        assert_eq!(input.0, 1);
        assert_eq!(target, [7]);
    }

    #[test]
    fn fragmented_lines_match_direct_reads_and_keep_output_atomic() {
        for size in 1..=16 {
            let mut input =
                std::io::BufReader::with_capacity(size, &b"abc\r\n1234\nok\n\xff\n\r"[..]);
            let mut target = [0; 3];
            assert_eq!(read_buffered_line(&mut target, &mut input).unwrap(), 3);
            assert_eq!(
                read_buffered_line(&mut target, &mut input)
                    .unwrap_err()
                    .kind(),
                std::io::ErrorKind::InvalidData
            );
            assert_eq!(&target, b"abc");
            assert_eq!(read_buffered_line(&mut target, &mut input).unwrap(), 2);
            assert_eq!(&target, b"okc");
            assert_eq!(read_buffered_line(&mut target, &mut input).unwrap(), 1);
            assert_eq!(target[0], 255);
            assert_eq!(read_buffered_line(&mut target, &mut input).unwrap(), 1);
            assert_eq!(target[0], b'\r');
            assert_eq!(read_buffered_line(&mut target, &mut input).unwrap(), -1);
        }
    }

    #[test]
    fn failed_input_replacement_discards_pending_data() {
        let line = PendingLine::default();
        line.read_from(&b"old"[..]).unwrap();
        assert!(line.read_from(&b"\xff\n"[..]).is_err());
        let mut target = [7; 3];
        assert!(line.copy(&mut target, 0, 3).is_err());
        assert_eq!(target, [7; 3]);
    }

    #[test]
    fn oversized_input_is_drained_without_touching_the_destination() {
        let mut input = &b"longer than two bytes\r\nok\r\n\nx"[..];
        let mut target = [42; 2];
        assert!(read_buffered_line(&mut target, &mut input).is_err());
        assert_eq!(target, [42, 42]);
        assert_eq!(read_buffered_line(&mut target, &mut input).unwrap(), 2);
        assert_eq!(&target, b"ok");
        assert_eq!(read_buffered_line(&mut [], &mut input).unwrap(), 0);
        assert_eq!(read_buffered_line(&mut target, &mut input).unwrap(), 1);
        assert_eq!(&target, b"xk");
        assert_eq!(read_buffered_line(&mut target, &mut input).unwrap(), -1);
    }

    #[test]
    fn physical_imports_require_their_exact_grant_and_shape() {
        use HostCapability::*;
        assert!(accepts_import(&[ConsoleReadLine], "read_line_len", 0, 1));
        assert!(accepts_import(&[ConsoleReadLine], "read_line_copy", 2, 0));
        assert!(!accepts_import(&[ConsoleReadScalar], "read_line_len", 0, 1));
        assert!(!accepts_import(&[ConsoleDenied], "read_line_copy", 1, 0));
        assert!(!accepts_import(GRANTS, "read_line", 0, 1));
        assert!(!accepts_import(&[], "console_granted", 0, 1));
        for (cap, name, args, results) in [
            (ConsoleWriteByte, "write_byte", 1, 0),
            (ConsoleWriteBytes, "write_bytes", 2, 1),
            (ConsoleWriteError, "write_error", 2, 0),
            (ConsoleFlush, "flush", 1, 0),
            (ConsoleIsTerminal, "is_terminal", 1, 1),
        ] {
            assert!(accepts_import(&[cap], name, args, results));
            assert!(!accepts_import(&[ConsoleWriteStr], name, args, results));
            assert!(!accepts_import(GRANTS, name, args, 1 - results));
        }
    }

    #[test]
    fn invalid_console_arguments_fail_before_output() {
        let mut output = Vec::new();
        assert!(write_text(&mut output, &[255], 0, 1, "write_error").is_err());
        assert!(write_text(&mut output, b"ok", 1, 2, "write_error").is_err());
        assert!(output.is_empty());
        assert!(write_bytes(b"ok", -1, 2)
            .unwrap_err()
            .to_string()
            .contains("overflow"));
        assert!(write_byte(256).is_err());
        assert!(flush(0).is_err());
        assert!(is_terminal(3).is_err());
    }

    #[test]
    fn pending_input_is_isolated_between_runs() {
        let first = PendingLine::default();
        let second = PendingLine::default();
        assert_eq!(first.read_from(&b"*\r\n"[..]).unwrap(), 1);
        let mut memory = [0];
        assert!(second.copy(&mut memory, 0, 1).is_err());
        first.copy(&mut memory, 0, 1).unwrap();
        assert_eq!(memory, [42]);
    }
    #[test]
    fn read_line_copy_checks_pending_line_length_and_bounds() {
        let pending = PendingLine::default();
        let mut memory = [0u8; 16];
        let missing = pending.copy(&mut memory, 0, 0).unwrap_err();
        assert!(missing.to_string().contains("without a pending line"));

        pending.read_from(&b"abc"[..]).unwrap();
        let mismatch = pending.copy(&mut memory, 0, 2).unwrap_err();
        assert!(mismatch.to_string().contains("length mismatch"));
        // A failed copy consumes the line; the guest must ask again.
        assert!(pending.copy(&mut memory, 0, 3).is_err());

        pending.read_from(&b"abc"[..]).unwrap();
        let oob = pending.copy(&mut memory, 15, 3).unwrap_err();
        assert!(oob.to_string().contains("out of bounds"));

        pending.read_from(&b"abc"[..]).unwrap();
        let overflow = pending.copy(&mut memory, -1, 3).unwrap_err();
        assert!(overflow.to_string().contains("out of bounds"));

        pending.read_from("é".as_bytes()).unwrap();
        pending.copy(&mut memory, 4, 2).unwrap();
        assert_eq!(&memory[4..6], "é".as_bytes());
    }

    #[test]
    fn guest_range_checks_bounds_and_overflow() {
        let memory = [0u8; 16];
        assert_eq!(guest_range(&memory, 4, 8, "read_into").unwrap(), 4..12);
        assert_eq!(guest_range(&memory, 16, 0, "read_into").unwrap(), 16..16);
        let past = guest_range(&memory, 9, 8, "read_into").unwrap_err();
        assert!(past.to_string().contains("out of bounds"));
        // A negative pointer is the unsigned address 0xFFFF_FFFF, far outside memory.
        let high = guest_range(&memory, -1, 8, "read_line_into").unwrap_err();
        assert!(high.to_string().contains("out of bounds"));
    }
}
