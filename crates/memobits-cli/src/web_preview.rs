//! Local, read-only preview of a completed browser build.
use super::args::{ensure_help_end, is_help, take_value};
use super::errors::{CliError, CliResult};
use super::outcome::CommandOutcome;
use super::web_build::{python, PYTHON};
use std::ffi::OsString;
use std::process::{Command, Stdio};

pub(super) fn serve(mut args: impl Iterator<Item = OsString>) -> CliResult<CommandOutcome> {
    let Some(directory) = args.next() else {
        return Err(CliError::usage("serve requires a Web output directory"));
    };
    if is_help(&directory) {
        ensure_help_end(args.next().is_some())?;
        return Ok(CommandOutcome::success(super::help()));
    }
    if directory.is_empty() || directory.to_string_lossy().starts_with('-') {
        return Err(CliError::usage("expected mb serve DIRECTORY [--port N]"));
    }
    let port = match args.next() {
        None => 8000,
        Some(flag) if flag == "--port" => take_value(&mut args, "--port requires a number")?
            .to_str()
            .filter(|s| s.bytes().all(|b| b.is_ascii_digit()))
            .and_then(|s| s.parse::<u16>().ok())
            .ok_or_else(|| CliError::usage("expected a port in 0..65535"))?,
        _ => return Err(CliError::usage("expected mb serve DIRECTORY [--port N]")),
    };
    if args.next().is_some() {
        return Err(CliError::usage("expected mb serve DIRECTORY [--port N]"));
    }
    let interpreter = python()
        .ok_or_else(|| CliError::usage(format!("serve requires Python 3 ({PYTHON} on PATH)")))?;
    let mut child = Command::new(interpreter)
        .args([
            "-I",
            "-S",
            "-B",
            "-X",
            "utf8",
            "-c",
            include_str!("web_preview.py"),
        ])
        .arg(directory)
        .arg(port.to_string())
        .stdin(Stdio::piped())
        .spawn()
        .map_err(|e| CliError::file(PYTHON, e))?;
    // Keep the pipe open through wait. If mb exits first (including Ctrl+C),
    // EOF shuts the child down even when only the parent received the signal.
    let _lifetime = child.stdin.take();
    let status = child.wait().map_err(|e| CliError::file(PYTHON, e))?;
    Ok(CommandOutcome::report(String::new(), status.success()))
}
