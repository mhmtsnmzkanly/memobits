// Emission, lowering and ABI helpers carry their context explicitly (layout, frame,
// function, locals, ...). Bundling those into one-use parameter structs would
// add indirection without clarifying the code, so the lint is allowed here.
#![allow(clippy::too_many_arguments)]

mod args;
mod artifacts;
mod compiler;
mod component;
mod diagnostics;
mod errors;
mod execution;
mod external_sources;
mod format_report;
mod formatting;
mod lockfile;
mod lsp;
mod outcome;
mod permissions;
mod presentation;
mod project_commands;
mod project_files;
mod publication;
mod standalone;
mod test_report;
mod testing;

use args::{ensure_help_end, is_help};
use errors::{CliError, CliResult};
use outcome::{CommandOutcome, CommandReport};
use std::{ffi::OsString, process::ExitCode};

const HELP: &str = "Memobits project tools\n\nUsage: mb project [--project PATH]\n       mb init [DIRECTORY]\n       mb info|deps|clean [--project PATH] [--host NAME]\n       mb check syntax|analyze|ownership FILE\n       mb check ownership-project|lock [--project PATH]\n       mb syntax FILE\n       mb analyze FILE\n       mb ownership FILE\n       mb resolve [--project PATH] [--lib]\n       mb analyze-project [--project PATH] [--lib]\n       mb ownership-project [--project PATH] [--lib]\n       mb build [--project PATH] [--lib] [--core] [--output PATH]\n       mb check [--project PATH] [--lib]\n       mb build --tests [--project PATH] [--output PATH]\n       mb check --tests [--project PATH]\n       mb run [--project PATH] [--fuel N | --no-fuel-limit]\n       mb run FILE.wasm [--entry NAME] [--project PATH] [--fuel N | --no-fuel-limit]\n       mb test [--project PATH] [--fuel N | --no-fuel-limit] [FILTER]\n       mb test FILE.wasm [--project PATH] [--fuel N | --no-fuel-limit] [FILTER]\n       mb fmt [--check] [--project PATH | FILE...]\n       mb --help\n\nCommands:\n  init             Create a project and entry file\n  info             Display the selected project\n  deps             Show resolved dependency edges\n  clean            Remove verified default artifacts for the selected host\n  syntax FILE      Parse one source file (no semantic checking)\n  analyze FILE     Check standalone types and loop control (no ownership)\n  ownership FILE   Check supported typed IR moves and loans\n  analyze-project  Check types across reachable local modules (no ownership)\n  ownership-project Check supported typed IR moves and loans across modules\n  build            Build a Component and WIT or a Core module with --core\n  check            Run every build stage without writing an artifact\n  run              Run the application entry or a Wasm artifact\n  test             Run the project's `test fn` items (or those in a test artifact)\n  fmt              Format source modules in place to the canonical style (see docs/language/formatting.md)\n  project          Display the manifest and sorted source-module inventory\n  resolve          Resolve reachable local modules and names from the target root\n\nOptions:\n  --host NAME      Select a source target (cli or core)\n  --allow LIST     Grant console,args,wall,monotonic,random or all\n  --allow-env NAME Grant a named environment variable (repeatable, even with all)\n  --allow-read NAME=PATH   Snapshot a named UTF-8 file\n  --allow-write NAME=PATH  Permit creation of a new file\n  -- ARG...        Pass guest arguments after all options\n  --project PATH   Select a manifest file (default: ./project.toml)\n  --check          fmt: list files that would change and exit 1 without writing\n  --lib            Resolve library exports instead of the application entry\n  --core      Build a supported application or library component\n  --fold-constants build: fold safe integer literal operations\n  --return-copies  build: forward final scalar local reads\n  --fixed-indices  build: remove proven fixed-array bounds checks\n  --inline-comparisons  build: inline direct i32 comparisons in small loops\n  --dead-code      build: prune constant scalar branches and unused literals\n  --strip          build: omit the trap location table (smaller artifact, traps report no source location)\n  --tests          Build or check the test artifact (every `test fn`) instead of the app or library\n  FILTER           Run only tests whose qualified name (module::name) contains FILTER\n  --output PATH    Write the Wasm artifact at PATH\n  --entry NAME     Select an export in a Wasm artifact (default: main)\n  --exit-code      run or exec: use the guest status and omit the result line\n  --fuel N         Run with at most N fuel units (positive integer; default 10000000000)\n  --no-fuel-limit  Run without an execution fuel limit\n  -h, --help       Show this help\n\nBuild emits a Component, WIT and JSON at target/<host>/<name>.component.* or target/<host>/<name>.lib.component.* beside the manifest. Use --core for a Core module and JSON without the .component suffix. It supports the implemented primitive, fixed-array, struct and enum subset, internal calls and internal primitive/aggregate references; application entries can return primitive `T?`, scalar options through 32 levels, `T ! E` or `T ?! E` (rendered Some(v), None, Some(None), Some(Some(v)), Ok(v), Ok(Some(v)), Ok(None) or Err(...)). Library exports support scalar signatures, primitive options and outcomes with owned scalar parameters, and supported aggregate and borrowed String result shapes. The CLI host profile supports typed console imports for integer output (`write_i32`), Unicode scalar input (`read_scalar`; EOF is 0x110000), Unicode scalar output (`write_scalar`), UTF-8 string output (`write_str`), line input as an owned string (`read_line`, needs the alloc layer), and alloc-free line or raw byte input into a fixed `array<u8, N>` buffer (`read_line_into`, `read_into`); text input rejects invalid and truncated UTF-8 (the buffer reads leave validation to `view_str`). Run compiles source and artifacts through the same WebAssembly runtime with a fuel budget and prints results by default. Use --exit-code to return the guest status. Ownership commands check the supported typed IR subset; success is not a complete language safety guarantee. Check validates resolution, types, lowering, IR and Core Wasm layout without publishing an artifact; unlike build and run it also checks every project module, reachable or not, and every test. A top-level `test fn name() { ... }` (no parameters, no result, never `pub`) is type-checked by check and test but never included in the application or library artifact, and build and run ignore tests. `mb test` compiles every test of every project module into a test artifact (exports named `test::<module>::<name>`), runs each test in a fresh instance under the normal fuel and stack limits, prints `test <module>::<name> ... ok` or `... FAILED` (with the trap reason and source location; a false `assert(condition)` traps with `assertion failed`), prints a summary line, and exits 1 if any test failed or the project did not compile (0 when all pass, including zero tests). `mb build --tests` writes the test artifact (default target/<host>/<name>.tests.wasm) and `mb test FILE.wasm` runs it with the same report.\n";

fn help() -> String {
    let help = HELP
        .replace(
            "       mb check [--project PATH] [--lib]\n",
            "       mb check [--project PATH] [--lib] [--locked]\n       mb lock [--check] [--project PATH]\n",
        )
        .replace("mb build [--project PATH] [--lib] [--core] [--output PATH]", "mb build [--project PATH] [--lib] [--core] [--strip] [--fold-constants] [--dead-code] [--inline-comparisons] [--fixed-indices] [--return-copies] [--locked] [--output PATH]")
        .replace("mb run [--project PATH] [--fuel", "mb run [--project PATH] [--locked] [--fuel")
        .replace("mb test [--project PATH] [--fuel", "mb test [--project PATH] [--locked] [--fuel")
        .replace("  check            Run every build stage without writing an artifact", "  check            Run every build stage without writing an artifact\n  lock             Write or verify the local dependency lock file")
        .replace("  --check          fmt: list files", "  --locked         Require and validate memobits.lock\n  --check          fmt: list files")
        .replace(
            "       mb fmt [--check] [--project PATH | FILE...]\n       mb --help",
            "       mb fmt [--check] [--project PATH | FILE...]\n       mb lsp\n       mb --help",
        )
        .replace(
            "  project          Display the manifest and sorted source-module inventory",
            "  lsp              Start the Language Server Protocol over stdio\n  project          Display the manifest and sorted source-module inventory",
        );
    #[cfg(feature = "wasmtime")]
    let help = help.replace("       mb test [--project", "       mb exec [--project PATH] [--host NAME] [--allow LIST]\n       mb exec FILE.wasm [--entry NAME] [--project PATH] [--fuel N | --no-fuel-limit]\n       mb test [--project")
        .replace("  test             Run", "  exec             Run source or an artifact using Wasmtime\n  test             Run");
    help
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
    if command == "init" {
        return project_files::init(args).map(CommandReport::Plain);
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
    if command == "run" {
        return execution::run_command(args.collect(), false).map(CommandReport::Plain);
    }
    if command == "exec" {
        #[cfg(feature = "wasmtime")]
        return execution::run_command(args.collect(), true).map(CommandReport::Plain);
        #[cfg(not(feature = "wasmtime"))]
        return Err(CliError::usage(
            "exec is unavailable: CLI was built without the wasmtime feature",
        ));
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
    match std::thread::Builder::new()
        .name("mb".into())
        .stack_size(COMPILER_STACK_SIZE)
        .spawn(run)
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

fn run() -> ExitCode {
    let mut args = std::env::args_os().skip(1);
    if let Some(command) = args.next() {
        if command == "lsp" {
            let lsp_args = args.collect::<Vec<_>>();
            if lsp_args.len() == 1 && is_help(&lsp_args[0]) {
                println!("{}", help());
                return ExitCode::SUCCESS;
            }
            return match lsp::run(lsp_args) {
                Ok(()) => ExitCode::SUCCESS,
                Err(error) => {
                    eprintln!("mb lsp: {error}");
                    ExitCode::FAILURE
                }
            };
        }
        return presentation::emit(dispatch(std::iter::once(command).chain(args)));
    }
    presentation::emit(dispatch(std::iter::empty()))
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
        #[cfg(feature = "wasmtime")]
        assert_eq!(command(&["exec", "--help"]), expected);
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

    #[cfg(not(feature = "wasmtime"))]
    #[test]
    fn exec_without_feature_remains_a_usage_error() {
        let outcome = command(&["exec", "--help"]);
        assert_eq!(
            outcome.errors(),
            &[CliError::usage(
                "exec is unavailable: CLI was built without the wasmtime feature"
            )]
        );
        assert!(outcome.stdout().is_empty());
        assert_eq!(outcome.exit_code(), ExitCode::FAILURE);
    }
}
