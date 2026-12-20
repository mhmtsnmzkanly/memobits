//! Runtime-only distribution. This binary has no compiler or project dependency.
use memobits_runner::{display_run_value, load, Launch};
use memobits_runtime::{run_with_host, RunOptions};
use std::{env, path::PathBuf, process::ExitCode};

#[cfg(not(feature = "wasmtime"))]
const HELP: &str = "Usage: mb-runtime run FILE.wasm [--exit-code] [--entry NAME] [--allow LIST] [--allow-env NAME] [--allow-read NAME=PATH] [--allow-write NAME=PATH] [--fuel N | --no-fuel-limit] [-- ARG...]";
#[cfg(feature = "wasmtime")]
const HELP: &str = "Usage: mb-runtime run|exec FILE.wasm [--exit-code] [--entry NAME] [--allow LIST] [--allow-env NAME] [--allow-read NAME=PATH] [--allow-write NAME=PATH] [--fuel N | --no-fuel-limit] [-- ARG...]";

fn execute() -> Result<u8, String> {
    let mut args = env::args_os().skip(1);
    let exec = match args.next().as_deref().and_then(|s| s.to_str()) {
        Some("run") => false,
        #[cfg(feature = "wasmtime")]
        Some("exec") => true,
        Some("-h" | "--help") => {
            println!("{HELP}");
            return Ok(0);
        }
        _ => return Err(HELP.into()),
    };
    let path = PathBuf::from(args.next().ok_or(HELP)?);
    if matches!(path.to_str(), Some("--help" | "-h")) && args.next().is_none() {
        println!("{HELP}");
        return Ok(0);
    }
    if path.as_os_str().is_empty() || path.as_os_str().as_encoded_bytes().starts_with(b"-") {
        return Err(HELP.into());
    }
    let mut entry = None;
    let mut launch = Launch::default();
    let mut exit_code = false;
    let mut fuel = None;
    while let Some(arg) = args.next() {
        if launch.take(&arg, &mut args).map_err(|e| e.to_string())? {
            continue;
        }
        let mut next = || {
            args.next()
                .and_then(|a| a.into_string().ok())
                .filter(|s| !s.is_empty() && !s.starts_with('-'))
                .ok_or(HELP)
        };
        match arg.to_str() {
            Some("--exit-code") if !exit_code => exit_code = true,
            Some("--entry") if entry.is_none() => entry = Some(next()?),
            Some("--fuel") if fuel.is_none() => {
                fuel = Some(Some(
                    next()?.parse::<u64>().ok().filter(|n| *n > 0).ok_or(HELP)?,
                ))
            }
            Some("--no-fuel-limit") if fuel.is_none() => fuel = Some(None),
            _ => return Err(HELP.into()),
        }
    }
    let (bytes, header) = load(&path, false).map_err(|e| e.to_string())?;
    let header = header.ok_or("a memobits.artifact header is required")?;
    let caps = launch
        .resolve(&header.required, &header.optional)
        .map_err(|e| e.to_string())?;
    let options = RunOptions {
        fuel: fuel.unwrap_or(Some(memobits_runtime::DEFAULT_FUEL)),
    };
    let entry = entry.as_deref().unwrap_or("main");
    let engine = if exec {
        #[cfg(feature = "wasmtime")]
        {
            memobits_runtime::exec_with_host
        }
        #[cfg(not(feature = "wasmtime"))]
        unreachable!()
    } else {
        run_with_host
    };
    let value = engine(&bytes, entry, &options, &caps).map_err(|e| e.to_string())?;
    if exit_code {
        return memobits_runner::guest_status(value).map_err(|e| e.to_string());
    }
    println!("Result: {}", display_run_value(value));
    Ok(0)
}

fn main() -> ExitCode {
    match execute() {
        Ok(status) => ExitCode::from(status),
        Err(e) => {
            eprintln!("{e}");
            ExitCode::FAILURE
        }
    }
}
