//! Browser distribution commands. The standard builder stages the fixed SDK
//! and public site. Only the current compiler may generate its Wasm and descriptor.
use super::args::{ensure_help_end, ensure_unique, is_help, set_flag, take_project, take_value};
use super::errors::{CliError, CliResult};
use super::outcome::CommandOutcome;
use std::ffi::OsString;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

pub(super) const PYTHON: &str = if cfg!(windows) {
    "python.exe"
} else {
    "python3"
};

/// Use absolute PATH entries only. A relative entry could select a program
/// in the current project instead of an installed interpreter.
pub(super) fn python() -> Option<PathBuf> {
    std::env::split_paths(&std::env::var_os("PATH")?)
        .filter(|p| p.is_absolute())
        .map(|dir| dir.join(PYTHON))
        .find(|p| p.is_file())
}

pub(super) fn descriptor(mut args: impl Iterator<Item = OsString>) -> CliResult<CommandOutcome> {
    let Some(path) = args.next() else {
        return Err(CliError::usage("web-descriptor requires a Wasm path"));
    };
    if is_help(&path) {
        ensure_help_end(args.next().is_some())?;
        return Ok(CommandOutcome::success(super::help()));
    }
    if path.is_empty() || path.to_string_lossy().starts_with('-') || args.next().is_some() {
        return Err(CliError::usage("web-descriptor requires one Wasm path"));
    }
    let descriptor = memobits_runner::web_descriptor(Path::new(&path))?;
    Ok(CommandOutcome::success(format!("{descriptor}\n")))
}

pub(super) fn build(mut args: impl Iterator<Item = OsString>) -> CliResult<CommandOutcome> {
    let mut selected = None;
    let mut output = None;
    let mut web = false;
    while let Some(arg) = args.next() {
        if is_help(&arg) {
            ensure_help_end(args.next().is_some())?;
            return Ok(CommandOutcome::success(super::help()));
        }
        match arg.to_str() {
            Some("--web") => set_flag(&mut web, "--web")?,
            Some("--project") => take_project(&mut selected, &mut args)?,
            Some("--output") => {
                ensure_unique(output.is_some(), "--output")?;
                output = Some(take_value(&mut args, "--output requires a directory")?);
            }
            _ => {
                return Err(CliError::usage(
                    "build --web accepts only --project and --output",
                ))
            }
        }
    }
    let output = output.ok_or_else(|| CliError::usage("build --web requires --output DIR"))?;
    let mut project = selected.unwrap_or_else(|| PathBuf::from("."));
    if project.ends_with("project.toml") && !project.is_dir() {
        project.pop();
        if project.as_os_str().is_empty() {
            project.push(".");
        }
    }
    if !project.is_dir() {
        return Err(CliError::usage(
            "expected a Web project directory containing policy.json and src/main.mb",
        ));
    }

    let sdk = super::web_project::sdk()?;
    let compiler = std::env::current_exe().map_err(|e| CliError::file("mb", e))?;
    let interpreter = python().ok_or_else(|| {
        CliError::usage(format!("build --web requires Python 3 ({PYTHON} on PATH)"))
    })?;
    let status = Command::new(interpreter)
        .args(["-I", "-S", "-B", "-X", "utf8"])
        .arg(sdk.join("build.py"))
        .arg("--")
        .arg(project)
        .arg(&output)
        .env("MEMOBITS_MB", compiler)
        .env_remove("MEMOBITS_DESCRIPTOR")
        .stdout(Stdio::null())
        .status()
        .map_err(|e| CliError::file(PYTHON, e))?;
    if !status.success() {
        // Compilation and publication diagnostics are already on stderr.
        return Ok(CommandOutcome::report(String::new(), false));
    }
    Ok(CommandOutcome::success(format!(
        "Built {}\n",
        Path::new(&output).display()
    )))
}
