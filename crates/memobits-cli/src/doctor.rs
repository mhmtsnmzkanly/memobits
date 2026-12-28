//! A read-only report. Never execute a program discovered beside mb or on PATH.
use super::args::{ensure_help_end, is_help};
use super::errors::{CliError, CliResult};
use super::outcome::CommandOutcome;
use super::{web_build, web_project};
use std::ffi::OsString;

pub(super) fn report(mut args: impl Iterator<Item = OsString>) -> CliResult<CommandOutcome> {
    if let Some(arg) = args.next() {
        if is_help(&arg) {
            ensure_help_end(args.next().is_some())?;
            return Ok(CommandOutcome::success(super::help()));
        }
        return Err(CliError::usage("expected mb doctor"));
    }
    let version =
        memobits_runner::version_report("mb", env!("CARGO_PKG_VERSION"), std::iter::empty())
            .map_err(CliError::usage)?;
    let exe = std::env::current_exe().map_err(|e| CliError::file("mb", e))?;
    let runner = exe.with_file_name(format!("mb-runtime{}", std::env::consts::EXE_SUFFIX));
    let runtime = if runner.is_file() {
        "present beside mb (version not verified)"
    } else {
        "missing beside mb (optional for mb run)"
    };
    let sdk = match web_project::sdk() {
        Ok(path) => {
            let markers = [
                "build.py",
                "imports.toml",
                "index.html",
                "worker.mjs",
                "ui.mb",
                "example/src/main.mb",
                "example/policy.json",
            ];
            match markers.iter().find(|file| !path.join(file).is_file()) {
                Some(file) => format!("incomplete at {path:?} (missing {file})"),
                None => format!("found at {path:?} (key files present)"),
            }
        }
        Err(_) => "unavailable (install share/memobits/web beside mb)".to_owned(),
    };
    let python = match web_build::python() {
        Some(path) => format!("found {path:?} (version not verified)"),
        None => format!("missing {} on absolute PATH entries", web_build::PYTHON),
    };
    Ok(CommandOutcome::success(format!(
        "{version}\nCore: available through mb run\nmb-runtime: {runtime}\nWeb SDK: {sdk}\nPython 3.8+ for Web builds: {python}\n"
    )))
}
