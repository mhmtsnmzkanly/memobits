// Emission, lowering and ABI helpers carry their context explicitly (layout, frame,
// function, locals, ...). Bundling those into one-use parameter structs would
// add indirection without clarifying the code, so the lint is allowed here.
#![allow(clippy::too_many_arguments)]

mod args;
mod artifacts;
mod build_cache;
mod compiler;
#[cfg(feature = "compiler-metrics")]
mod compiler_metrics;
mod component;
mod diagnostics;
mod doctor;
mod errors;
mod execution;
mod external_sources;
mod format_report;
mod formatting;
mod inspect;
mod lockfile;
mod lsp;
mod outcome;
mod permissions;
mod presentation;
mod profile;
mod project_commands;
mod project_files;
mod publication;
mod session;
mod size;
mod standalone;
mod test_report;
mod testing;
mod training;
mod web_build;
mod web_preview;
mod web_project;

use args::{ensure_help_end, is_help};
use errors::{CliError, CliResult};
use outcome::{CommandOutcome, CommandReport};
use std::{ffi::OsString, process::ExitCode};

const HELP: &str = r"Memobits project tools

Usage: mb project [--project PATH]
       mb init [DIRECTORY]
       mb init --lib [DIRECTORY]
       mb init --web [DIRECTORY]
       mb build --web [--project DIRECTORY] --output DIRECTORY
       mb doctor
       mb size FILE.wasm [--json]
       mb web-descriptor FILE.wasm
       mb serve DIRECTORY [--port N]
       mb info|deps|clean [--project PATH] [--host NAME]
       mb deps --why NAME [--project PATH] [--host NAME]
       mb debug [--project PATH] [--break MODULE:LINE] [--fuel N]
       mb profile|coverage [--project PATH] [--fuel N]
       mb check syntax|analyze|ownership FILE
       mb check ownership-project|lock [--project PATH]
       mb syntax FILE
       mb analyze FILE
       mb ownership FILE
       mb resolve [--project PATH] [--lib]
       mb analyze-project [--project PATH] [--lib]
       mb ownership-project [--project PATH] [--lib]
       mb build [--project PATH] [--lib] [--core] [--strip | --split-debug] [--fold-constants] [--dead-code] [--inline-comparisons] [--fixed-indices] [--return-copies] [--locked] [--output PATH] [--cache-dir DIR]
       mb build --lib --core --session [--project PATH] [--output PATH]
       mb check [--project PATH] [--lib] [--locked]
       mb lock [--check | --diff] [--project PATH]
       mb build --tests [--project PATH] [--output PATH]
       mb check --tests [--project PATH]
       mb run [--project PATH] [--locked] [--fuel N | --no-fuel-limit]
       mb platform FILE.wasm --policy POLICY.json [--engine wasmi|wasmtime] [--fuel N] [--exit-code]
       mb run FILE.wasm [--debug-file PATH] [--entry NAME] [--project PATH] [--fuel N | --no-fuel-limit]
       mb test [--project PATH] [--locked] [--fuel N | --no-fuel-limit] [FILTER]
       mb test FILE.wasm [--debug-file PATH] [--project PATH] [--fuel N | --no-fuel-limit] [FILTER]
       mb fmt [--check] [--project PATH | FILE...]
       mb lsp
       mb --version [--json]
       mb --help

Commands:
  debug            Step through a source app in a private Wasmi instance
  profile          Report source hits, CPU where available and linear memory growth
  coverage         Run source tests in isolation and report executable line hits
  doctor           Inspect installation files without running external tools
  init             Create a CLI, library or Web starter with a test
  serve            Preview a generated Web distribution on loopback
  info             Display the selected project
  deps             Show resolved dependency edges
  clean            Remove verified default artifacts for the selected host
  syntax FILE      Parse one source file (no semantic checking)
  analyze FILE     Check standalone types and loop control (no ownership)
  ownership FILE   Check supported typed IR moves and loans
  analyze-project  Check types across reachable local modules (no ownership)
  ownership-project Check supported typed IR moves and loans across modules
  build            Build a Component and WIT or a Core module with --core
  check            Run every build stage without writing an artifact
  lock             Write or verify the local dependency lock file
  run              Use Wasmi for source and Core, Wasmtime for Components
  platform         Run a Core event application under a host policy
  test             Run the project's `test fn` items (or those in a test artifact)
  fmt              Format source modules in place to the canonical style (see docs/language/formatting.md)
  lsp              Start the Language Server Protocol over stdio
  project          Display the manifest and sorted source-module inventory
  resolve          Resolve reachable local modules and names from the target root

Options:
  --engine NAME    Select wasmi or wasmtime for run or platform
  --host NAME      Select a source target (cli or core)
  --allow LIST     Grant console,args,wall,monotonic,random or all
  --allow-env NAME Grant a named environment variable (repeatable, even with all)
  --allow-cwd NAME Snapshot working directory under an env alias
  --allow-read NAME=PATH   Snapshot a named UTF-8 file
  --allow-write NAME=PATH  Permit creation of a new file only
  --allow-delete NAME=PATH Permit deletion of a named file
  --allow-move NAME=PATH   Permit a move source (destination needs --allow-write)
  -- ARG...        Pass guest arguments after all options
  --project PATH   Select a manifest file (default: ./project.toml)
  --locked         Require and validate memobits.lock
  --cache-dir DIR  Enable local build caching in DIR
  --session        Build a Core session library with --lib --core
  --policy PATH    Select the platform host policy
  --check          fmt: list files that would change and exit 1 without writing
  --lib            Resolve library exports instead of the application entry
  --core           Build a Core Wasm module instead of a Component
  --optimize       build: select verified optimizations from typed IR
  --profile-generate PATH  build: train once on an import-free application (profile only)
  --profile-report PATH  build: list recorded function calls as JSON without running the guest
  --profile-use PATH  build: use execution counts with --optimize
  --explain-optimizations  report decisions with --optimize
  --fold-constants build: fold safe integer literal operations
  --return-copies  build: forward final scalar local reads
  --fixed-indices  build: remove proven fixed-array bounds checks
  --inline-comparisons  build: inline direct i32 comparisons in small loops
  --dead-code      build: prune constant scalar branches and unused total computations
  --function-names  build: include standard Wasm function names for size reports
  --split-debug    build: detach trap locations into FILE.wasm.debug
  --debug-file PATH  run/test FILE.wasm: use matching detached trap locations
  --strip          build: omit the trap location table (smaller artifact, traps report no source location)
  --tests          Build or check the test artifact (every `test fn`) instead of the app or library
  FILTER           Run only tests whose qualified name (module::name) contains FILTER
  --output PATH    Write the Wasm artifact at PATH
  --entry NAME     Select an export in a Wasm artifact (default: main)
  --display-unsigned  run FILE.wasm only: show scalar i32/i64 bits as u32/u64 (conflicts with --exit-code)
  --exit-code      run or platform: use the guest status and omit the result line
  --fuel N         Run with at most N fuel units (positive integer; default 10000000000)
  --no-fuel-limit  Run without an execution fuel limit
  --version        Show tool version, target, engines and format versions
  -h, --help       Show this help

Build emits a Component, WIT and JSON at target/<host>/<name>.component.* or target/<host>/<name>.lib.component.* beside the manifest. Use --core for a Core module and JSON without the .component suffix. It supports the implemented primitive, fixed-array, struct and enum subset, internal calls and internal primitive/aggregate references; application entries can return primitive `T?`, scalar options through 32 levels, `T ! E` or `T ?! E` (rendered Some(v), None, Some(None), Some(Some(v)), Ok(v), Ok(Some(v)), Ok(None) or Err(...)). Library exports support scalar signatures, primitive options and outcomes with owned scalar parameters, and supported aggregate and borrowed String result shapes. The CLI host profile supports typed console imports for integer output (`write_i32`), Unicode scalar input (`read_scalar`; EOF is 0x110000), Unicode scalar output (`write_scalar`), UTF-8 string output (`write_str`), line input as an owned string (`read_line`, needs the alloc layer), and alloc-free line or raw byte input into a fixed `array<u8, N>` buffer (`read_line_into`, `read_into`); text input rejects invalid and truncated UTF-8 (the buffer reads leave validation to `view_str`). Run selects the engine from the Wasm encoding, applies a fuel budget and prints results by default. Use --exit-code to return the guest status. Ownership commands check the supported typed IR subset; success is not a complete language safety guarantee. Check validates resolution, types, lowering, IR and Core Wasm layout without publishing an artifact; unlike build and run it also checks every project module, reachable or not, and every test. A top-level `test fn name() { ... }` (no parameters, no result, never `pub`) is type-checked by check and test but never included in the application or library artifact, and build and run ignore tests. `mb test` compiles every test of every project module into a test artifact (exports named `test::<module>::<name>`), runs each test in a fresh instance under the normal fuel and stack limits, prints `test <module>::<name> ... ok` or `... FAILED` (with the trap reason and source location; a false `assert(condition)` traps with `assertion failed`), prints a summary line, and exits 1 if any test failed or the project did not compile (0 when all pass, including zero tests). `mb build --tests` writes the test artifact (default target/<host>/<name>.tests.wasm) and `mb test FILE.wasm` runs it with the same report.
";

fn help() -> String {
    HELP.to_owned()
}

fn plural(count: usize, noun: &str) -> String {
    format!("{count} {noun}{}", if count == 1 { "" } else { "s" })
}

fn dispatch(args: impl IntoIterator<Item = OsString>) -> CliResult<CommandReport> {
    let mut args = args.into_iter().peekable();
    let mut command = args
        .next()
        .ok_or_else(|| CliError::usage("expected a command; use mb --help"))?;
    if is_help(&command) {
        ensure_help_end(args.next().is_some())?;
        return Ok(CommandReport::Plain(CommandOutcome::success(help())));
    }
    if command == "profile" || command == "coverage" || command == "debug" {
        return inspect::command(&command, args).map(CommandReport::Plain);
    }
    if command == "doctor" {
        return doctor::report(args).map(CommandReport::Plain);
    }
    if command == "--version" {
        let report = memobits_runner::version_report("mb", env!("CARGO_PKG_VERSION"), args)
            .map_err(CliError::usage)?;
        return Ok(CommandReport::Plain(CommandOutcome::success(report + "\n")));
    }
    if command == "check"
        && args.peek().is_some_and(|a| {
            matches!(
                a.to_str(),
                Some("syntax" | "analyze" | "ownership" | "ownership-project" | "lock")
            )
        })
    {
        command = args.next().expect("peeked subcommand");
        if command == "lock" {
            return project_commands::project_command(
                command,
                std::iter::once(OsString::from("--check")).chain(args),
            )
            .map(CommandReport::Plain);
        }
    }
    if command == "info" {
        command = "project".into();
    }
    if command == "serve" {
        return web_preview::serve(args).map(CommandReport::Plain);
    }
    if command == "web-descriptor" {
        return web_build::descriptor(args).map(CommandReport::Plain);
    }
    if command == "build" {
        let options = args.collect::<Vec<_>>();
        if options.iter().any(|arg| arg == "--web") {
            return web_build::build(options.into_iter()).map(CommandReport::Plain);
        }
        return project_commands::project_command(command, options.into_iter())
            .map(CommandReport::Plain);
    }
    if command == "init" {
        if args.peek().is_some_and(|arg| arg == "--web") {
            args.next();
            return web_project::init(args).map(CommandReport::Plain);
        }
        return project_files::init(args).map(CommandReport::Plain);
    }
    if command == "size" {
        return size::command(args.collect()).map(CommandReport::Plain);
    }
    if command == "fmt" {
        return formatting::fmt_command(args.collect());
    }
    if command == "lock" {
        return project_commands::project_command(command, args).map(CommandReport::Plain);
    }
    if command == "test" {
        return testing::test_command(args.collect());
    }
    if command == "platform" {
        let (value, exit_code) =
            memobits_runner::platform::command(args.collect()).map_err(CliError::usage)?;
        if exit_code {
            return CommandOutcome::guest(memobits_runtime::RunValue::I32(value))
                .map(CommandReport::Plain);
        }
        return Ok(CommandReport::Plain(CommandOutcome::success(format!(
            "Result: i32({value})\n"
        ))));
    }
    if command == "run" {
        return execution::run_command(args.collect()).map(CommandReport::Plain);
    }
    if command == "syntax" || command == "analyze" || command == "ownership" {
        return standalone::source_command(command, args).map(CommandReport::Plain);
    }
    project_commands::project_command(command, args).map(CommandReport::Plain)
}

/// Stack size of the thread that runs a command. Parsing, checking, lowering
/// and emission recurse over the syntax tree; the parser bounds nesting at
/// `memobits_syntax::MAX_NESTING`, and this stack keeps that bound safe in
/// unoptimized builds too. The memory is reserved, not committed up front.
pub(crate) const COMPILER_STACK_SIZE: usize = 256 << 20;

fn main() -> ExitCode {
    // Help and version never enter the recursive compiler pipeline.
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    if args
        .first()
        .is_none_or(|command| is_help(command) || command == "--version")
    {
        return presentation::emit(dispatch(args));
    }

    match std::thread::Builder::new()
        .name("mb".into())
        .stack_size(COMPILER_STACK_SIZE)
        .spawn(move || run(args))
    {
        // A panic was already reported by the panic hook; use Rust's
        // conventional panic exit status.
        Ok(thread) => thread.join().unwrap_or(ExitCode::from(101)),
        Err(error) => {
            eprintln!("mb: cannot start the compiler thread: {error}");
            ExitCode::FAILURE
        }
    }
}

fn run(mut args: Vec<OsString>) -> ExitCode {
    #[cfg(feature = "compiler-metrics")]
    let _metrics = (args.first().is_some_and(|s| s == "build")
        && std::env::var_os("MEMOBITS_PHASES").is_some_and(|s| s == "1"))
    .then(memobits_diagnostics::metrics::start);
    if args.first().is_some_and(|command| command == "lsp") {
        args.remove(0);
        if args.len() == 1 && is_help(&args[0]) {
            println!("{}", help());
            return ExitCode::SUCCESS;
        }
        return match lsp::run(args) {
            Ok(()) => ExitCode::SUCCESS,
            Err(error) => {
                eprintln!("mb lsp: {error}");
                ExitCode::FAILURE
            }
        };
    }
    presentation::emit(dispatch(args))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn command(args: &[&str]) -> CommandOutcome {
        presentation::render(dispatch(args.iter().copied().map(OsString::from)))
    }

    #[test]
    fn command_help_uses_the_common_success_outcome() {
        let commands = [
            "fmt",
            "test",
            "run",
            "syntax",
            "analyze",
            "ownership",
            "project",
            "resolve",
            "analyze-project",
            "ownership-project",
            "build",
            "check",
            "lock",
        ];
        let expected = CommandOutcome::success(help());
        assert_eq!(command(&["--help"]), expected);
        for name in commands {
            assert_eq!(command(&[name, "--help"]), expected, "{name}");
        }
    }

    #[test]
    fn dispatch_errors_keep_empty_stdout_and_failure_status() {
        for args in [
            &[][..],
            &["unknown"][..],
            &["--help", "extra"][..],
            &["syntax"][..],
            &["build", "--tests", "--lib"][..],
            &["fmt", "--project"][..],
            &["test", "one", "two"][..],
        ] {
            let outcome = command(args);
            assert!(outcome.stdout().is_empty(), "{args:?}");
            assert_eq!(outcome.errors().len(), 1, "{args:?}");
            assert!(matches!(&outcome.errors()[0], CliError::Usage(_)));
            assert_eq!(outcome.exit_code(), ExitCode::FAILURE, "{args:?}");
        }
    }
}
