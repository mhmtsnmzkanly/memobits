//! Runtime-only distribution. This binary has no compiler or project dependency.
use memobits_runner::{display_artifact_value, Engine, Launch};
use memobits_runtime::RunOptions;
use std::{env, path::PathBuf, process::ExitCode};

const HELP: &str = "Usage: mb-runtime platform FILE.wasm --policy POLICY.json [--engine wasmi|wasmtime] [--fuel N] [--exit-code]\n       mb-runtime run FILE.wasm [--debug-file PATH] [--engine wasmi|wasmtime] [--exit-code | --display-unsigned] [--entry NAME] [--allow LIST] [--allow-env NAME] [--allow-cwd NAME] [--allow-read NAME=PATH] [--allow-write NAME=PATH] [--allow-delete NAME=PATH] [--allow-move NAME=PATH] [--fuel N | --no-fuel-limit] [-- ARG...]\n       mb-runtime --version [--json]\n  --display-unsigned  Show scalar i32/i64 result bits as u32/u64.";
fn execute() -> Result<u8, String> {
    let mut args = env::args_os().skip(1);
    let command = args.next();
    if command.as_deref().and_then(|s| s.to_str()) == Some("platform") {
        let (value, exit_code) = memobits_runner::platform::command(args.collect())?;
        if exit_code {
            return memobits_runner::guest_status(memobits_runtime::RunValue::I32(value))
                .map_err(|e| e.to_string());
        }
        println!("Result: i32({value})");
        return Ok(0);
    }
    match command.as_deref().and_then(|s| s.to_str()) {
        Some("run") => (),
        Some("--version") => {
            let report =
                memobits_runner::version_report("mb-runtime", env!("CARGO_PKG_VERSION"), args)?;
            println!("{report}");
            return Ok(0);
        }
        Some("-h" | "--help") => {
            println!("{HELP}");
            return Ok(0);
        }
        _ => return Err(HELP.into()),
    };
    let mut arguments = args.collect();
    let engine = Engine::take(&mut arguments).map_err(|e| e.to_string())?;
    let mut args = arguments.into_iter();
    let path = PathBuf::from(args.next().ok_or(HELP)?);
    if matches!(path.to_str(), Some("--help" | "-h")) && args.next().is_none() {
        println!("{HELP}");
        return Ok(0);
    }
    if path.as_os_str().is_empty() || path.as_os_str().as_encoded_bytes().starts_with(b"-") {
        return Err(HELP.into());
    }
    let mut debug = None;
    let mut entry = None;
    let mut launch = Launch::default();
    let mut exit_code = false;
    let mut display_unsigned = false;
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
            Some("--display-unsigned") if !display_unsigned => display_unsigned = true,
            Some("--display-unsigned") => {
                return Err("--display-unsigned may only be specified once".into())
            }
            Some("--debug-file") if debug.is_none() => {
                let path = args
                    .next()
                    .filter(|s| !s.is_empty() && !s.as_encoded_bytes().starts_with(b"-"))
                    .ok_or(HELP)?;
                debug = Some(PathBuf::from(path));
            }
            Some("--debug-file") => return Err("--debug-file may only be specified once".into()),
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
    if display_unsigned && exit_code {
        return Err("--display-unsigned conflicts with --exit-code".into());
    }
    let options = RunOptions {
        fuel: fuel.unwrap_or(Some(memobits_runtime::DEFAULT_FUEL)),
    };
    let entry = entry.as_deref().unwrap_or("main");
    let value = launch
        .run_with_debug(&path, entry, engine, &options, debug.as_deref())
        .map_err(|e| e.to_string())?;
    if exit_code {
        return memobits_runner::guest_status(value).map_err(|e| e.to_string());
    }
    println!(
        "Result: {}",
        display_artifact_value(value, display_unsigned)
    );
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
