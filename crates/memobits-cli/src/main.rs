mod compiler;
mod component;
mod execution;
mod formatting;
mod project_commands;
mod standalone;
mod testing;

use memobits_diagnostics::{
    render, render_with, write_location, Category, Diagnostic, DiagnosticCode, Severity, SourceFile,
};
use memobits_project::{Error, Project};
use memobits_runtime::HostCapability;
use std::{
    ffi::OsString,
    fs::{self, OpenOptions},
    io::Write as IoWrite,
    path::{Path, PathBuf},
    process::ExitCode,
    sync::atomic::{AtomicU64, Ordering},
};

const HELP: &str = "Memobits project tools\n\nUsage: mb project [--project PATH]\n       mb syntax FILE\n       mb analyze FILE\n       mb ownership FILE\n       mb resolve [--project PATH] [--lib]\n       mb analyze-project [--project PATH] [--lib]\n       mb ownership-project [--project PATH] [--lib]\n       mb build [--project PATH] [--lib] [--component] [--output PATH]\n       mb check [--project PATH] [--lib]\n       mb build --tests [--project PATH] [--output PATH]\n       mb check --tests [--project PATH]\n       mb run [--project PATH] [--fuel N | --no-fuel-limit]\n       mb run FILE.wasm [--entry NAME] [--project PATH] [--fuel N | --no-fuel-limit]\n       mb test [--project PATH] [--fuel N | --no-fuel-limit] [FILTER]\n       mb test FILE.wasm [--project PATH] [--fuel N | --no-fuel-limit] [FILTER]\n       mb fmt [--check] [--project PATH | FILE...]\n       mb --help\n\nCommands:\n  syntax FILE      Parse one source file (no semantic checking)\n  analyze FILE     Check standalone types and loop control (no ownership)\n  ownership FILE   Check supported typed IR moves and loans\n  analyze-project  Check types across reachable local modules (no ownership)\n  ownership-project Check supported typed IR moves and loans across modules\n  build            Compile the selected target to WebAssembly\n  check            Run every build stage without writing an artifact\n  run              Run the application entry or a Wasm artifact\n  test             Run the project's `test fn` items (or those in a test artifact)\n  fmt              Format source modules in place to the canonical style (see docs/design/formatting.md)\n  project          Display the manifest and sorted source-module inventory\n  resolve          Resolve reachable local modules and names from the target root\n\nOptions:\n  --project PATH   Select a manifest file (default: ./project.toml)\n  --check          fmt: list files that would change and exit 1 without writing\n  --lib            Resolve library exports instead of the application entry\n  --component      Build a supported application or library component\n  --tests          Build or check the test artifact (every `test fn`) instead of the app or library\n  FILTER           Run only tests whose qualified name (module::name) contains FILTER\n  --output PATH    Write the Wasm artifact at PATH\n  --entry NAME     Select an export in a Wasm artifact (default: main)\n  --fuel N         Run with at most N fuel units (positive integer; default 10000000000)\n  --no-fuel-limit  Run without an execution fuel limit\n  -h, --help       Show this help\n\nBuild defaults to target/memobits/app.wasm or target/memobits/library.wasm beside the selected manifest. It supports the implemented primitive, fixed-array, struct and enum subset, internal calls and internal primitive/aggregate references; application entries can return primitive `T?`, exactly `(i32?)?`, `T ! E` or `T ?! E` (rendered Some(v), None, Some(None), Some(Some(v)), Ok(v), Ok(Some(v)), Ok(None) or Err(...)). Library exports support owned scalar parameters and scalar, Unit, primitive option, or exact root Error outcome results. The CLI host profile supports one typed source-declared Wasm import, memobits:console.write_i32(i32) -> unit; other external signatures are unsupported. Run compiles source and artifacts through the same WebAssembly runtime with a fuel budget and prints results without using them as the process exit code. Ownership commands check the supported typed IR subset; success is not a complete language safety guarantee. Check runs the same stages as build (resolve, types, lowering, IR validation, Wasm layout gates) and reports the same diagnostics, but writes no artifact; unlike build and run it also checks every project module, reachable or not, and every test. A top-level `test fn name() { ... }` (no parameters, no result, never `pub`) is type-checked by check and test but never included in the application or library artifact, and build and run ignore tests. `mb test` compiles every test of every project module into a test artifact (exports named `test::<module>::<name>`), runs each test in a fresh instance under the normal fuel and stack limits, prints `test <module>::<name> ... ok` or `... FAILED` (with the trap reason and source location; a false `assert(condition)` traps with `assertion failed`), prints a summary line, and exits 1 if any test failed or the project did not compile (0 when all pass, including zero tests). `mb build --tests` writes the test artifact (default target/memobits/tests.wasm) and `mb test FILE.wasm` runs it with the same report.\n";

fn help() -> String {
    let help = HELP.to_owned();
    #[cfg(feature = "wasmtime")]
    let help = help.replace("       mb test [--project", "       mb exec FILE.wasm [--entry NAME] [--project PATH] [--fuel N | --no-fuel-limit]\n       mb test [--project")
        .replace("  test             Run", "  exec             Run a core Wasm artifact using Wasmtime\n  test             Run");
    help
}

static NEXT_TEMP: AtomicU64 = AtomicU64::new(0);

fn diagnostic(number: u16, message: impl Into<String>) -> String {
    render(
        &Diagnostic::new(
            DiagnosticCode::new(Category::Project, number).expect("static PE code"),
            Severity::Error,
            message,
        ),
        None,
    )
}

fn host_capabilities(project: Option<&Project>) -> Vec<HostCapability> {
    project
        .and_then(|project| project.manifest.host.as_ref())
        .into_iter()
        .flat_map(|host| &host.imports)
        .filter_map(|import| {
            (import.module == "memobits:console" && import.name == "write_i32")
                .then_some(HostCapability::ConsoleWriteI32)
        })
        .collect()
}

fn project_error(error: Error) -> String {
    let code = match &error {
        Error::Io { .. } => 1,
        Error::Toml(_) => 2,
        Error::Invalid(_) => 3,
        Error::Build(_) => 7,
    };
    diagnostic(code, error.to_string())
}

fn render_in(diagnostic: &Diagnostic, resolution: &memobits_resolve::Resolution) -> String {
    render_with(diagnostic, &|id| {
        resolution
            .modules
            .values()
            .find(|module| module.id == id)
            .map(|module| SourceFile {
                id: module.id,
                name: module.path.to_str().unwrap_or("<source>"),
                text: &module.text,
            })
    })
}

/// Print non-failing warnings to stderr immediately, so they appear before any
/// error the command later returns and never change the exit status.
fn print_warnings(warnings: &[Diagnostic], resolution: &memobits_resolve::Resolution) {
    for warning in warnings {
        eprint!("{}", render_in(warning, resolution));
    }
}

fn render_source_diagnostics(
    diagnostics: &[Diagnostic],
    resolution: &memobits_resolve::Resolution,
) -> String {
    diagnostics
        .iter()
        .map(|diagnostic| render_in(diagnostic, resolution))
        .collect()
}

fn plural(count: usize, noun: &str) -> String {
    format!("{count} {noun}{}", if count == 1 { "" } else { "s" })
}

fn default_build_output(project: &Project, library: bool) -> PathBuf {
    project
        .manifest_path
        .parent()
        .unwrap_or(Path::new("."))
        .join("target")
        .join("memobits")
        .join(if library { "library.wasm" } else { "app.wasm" })
}

fn write_atomically(path: &Path, bytes: &[u8]) -> Result<(), String> {
    let parent = path
        .parent()
        .filter(|parent| !parent.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    fs::create_dir_all(parent)
        .map_err(|error| diagnostic(1, format!("{}: {error}", parent.display())))?;
    let mut temp_path = None;
    let mut temp_file = None;
    for _ in 0..16 {
        let sequence = NEXT_TEMP.fetch_add(1, Ordering::Relaxed);
        let candidate = parent.join(format!(
            ".memobits-build-{}-{sequence}.tmp",
            std::process::id()
        ));
        match OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&candidate)
        {
            Ok(file) => {
                temp_path = Some(candidate);
                temp_file = Some(file);
                break;
            }
            Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(error) => return Err(diagnostic(1, format!("{}: {error}", candidate.display()))),
        }
    }
    let Some(temp_path) = temp_path else {
        return Err(diagnostic(1, "could not allocate a temporary build output"));
    };
    let mut temp_file = temp_file.expect("temporary file path and handle are paired");
    if let Err(error) = temp_file
        .write_all(bytes)
        .and_then(|()| temp_file.sync_all())
    {
        let _ = fs::remove_file(&temp_path);
        return Err(diagnostic(1, format!("{}: {error}", temp_path.display())));
    }
    drop(temp_file);
    if let Err(error) = fs::rename(&temp_path, path) {
        let _ = fs::remove_file(&temp_path);
        return Err(diagnostic(1, format!("{}: {error}", path.display())));
    }
    Ok(())
}

fn runtime_error(error: memobits_runtime::RunError) -> String {
    use memobits_runtime::RunError;
    let code = match &error {
        RunError::Validate(_) => 1,
        RunError::UnsupportedImport { .. } => 2,
        RunError::Instantiate(_) => 3,
        RunError::MissingExport(_) => 4,
        RunError::Signature(_) => 5,
        RunError::FuelExhausted => 6,
        RunError::Trap(_) => 7,
        RunError::StackOverflow => 8,
        RunError::Checked { .. } => 7,
        RunError::EntryAbi(_) => 9,
    };
    let message = match &error {
        RunError::FuelExhausted => format!(
            "{error}; raise the budget with --fuel N or run without a limit using --no-fuel-limit"
        ),
        _ => error.to_string(),
    };
    if let RunError::Checked {
        reason,
        location: Some(location),
    } = &error
    {
        let mut output = format!("error[RE{code:03}]: {}\n", reason.message());
        write_location(
            &mut output,
            &location.file,
            location.line as usize,
            location.column as usize,
            location.width as usize,
            &location.text,
        );
        return output;
    }
    let message = match &error {
        RunError::Checked { reason, .. } => reason.message().to_owned(),
        _ => message,
    };
    render(
        &Diagnostic::new(
            DiagnosticCode::new(Category::Runtime, code).expect("static RE code"),
            Severity::Error,
            message,
        ),
        None,
    )
}

/// The `--fuel N` and `--no-fuel-limit` options shared by both run forms.
#[derive(Default)]
struct FuelArgs {
    limit: Option<u64>,
    unlimited: bool,
}

impl FuelArgs {
    /// Consumes `arg` (and its value, if any) when it is a fuel option.
    fn take(
        &mut self,
        arg: &OsString,
        args: &mut impl Iterator<Item = OsString>,
    ) -> Result<bool, String> {
        match arg.to_str() {
            Some("--no-fuel-limit") => {
                if self.unlimited {
                    return Err(diagnostic(4, "--no-fuel-limit may only be specified once"));
                }
                self.unlimited = true;
                Ok(true)
            }
            Some("--fuel") => {
                if self.limit.is_some() {
                    return Err(diagnostic(4, "--fuel may only be specified once"));
                }
                let value = args
                    .next()
                    .ok_or_else(|| diagnostic(4, "--fuel requires a positive integer"))?;
                let text = value.to_string_lossy();
                let limit = text
                    .parse::<u64>()
                    .ok()
                    .filter(|limit| *limit > 0)
                    .ok_or_else(|| {
                        diagnostic(
                            4,
                            format!("--fuel requires a positive integer, found '{text}'"),
                        )
                    })?;
                self.limit = Some(limit);
                Ok(true)
            }
            _ => Ok(false),
        }
    }

    fn options(&self) -> Result<memobits_runtime::RunOptions, String> {
        if self.unlimited && self.limit.is_some() {
            return Err(diagnostic(
                4,
                "--fuel and --no-fuel-limit cannot be used together",
            ));
        }
        Ok(memobits_runtime::RunOptions {
            fuel: if self.unlimited {
                None
            } else {
                Some(self.limit.unwrap_or(memobits_runtime::DEFAULT_FUEL))
            },
        })
    }
}

fn run(args: impl IntoIterator<Item = OsString>) -> Result<String, String> {
    let mut args = args.into_iter();
    let command = args
        .next()
        .ok_or_else(|| diagnostic(4, "expected a command; use mb --help"))?;
    if command == "--help" || command == "-h" {
        if args.next().is_some() {
            return Err(diagnostic(4, "unexpected arguments after --help"));
        }
        return Ok(help());
    }
    if command == "run" {
        return execution::run_command(args.collect(), false);
    }
    if command == "exec" {
        #[cfg(feature = "wasmtime")]
        return execution::run_command(args.collect(), true);
        #[cfg(not(feature = "wasmtime"))]
        return Err(diagnostic(
            4,
            "exec is unavailable: CLI was built without the wasmtime feature",
        ));
    }
    if command == "syntax" || command == "analyze" || command == "ownership" {
        return standalone::source_command(command, args);
    }
    project_commands::project_command(command, args)
}

fn main() -> ExitCode {
    let mut arguments = std::env::args_os().skip(1).peekable();
    if arguments.peek().is_some_and(|command| command == "fmt") {
        arguments.next();
        return match formatting::fmt_command(arguments.collect()) {
            Ok(outcome) => {
                print!("{}", outcome.stdout);
                eprint!("{}", outcome.stderr);
                if outcome.ok {
                    ExitCode::SUCCESS
                } else {
                    ExitCode::FAILURE
                }
            }
            Err(error) => {
                eprint!("{error}");
                ExitCode::FAILURE
            }
        };
    }
    if arguments.peek().is_some_and(|command| command == "test") {
        arguments.next();
        return match testing::test_command(arguments.collect()) {
            Ok((report, passed)) => {
                print!("{report}");
                if passed {
                    ExitCode::SUCCESS
                } else {
                    ExitCode::FAILURE
                }
            }
            Err(error) => {
                eprint!("{error}");
                ExitCode::FAILURE
            }
        };
    }
    match run(arguments) {
        Ok(output) => {
            print!("{output}");
            ExitCode::SUCCESS
        }
        Err(error) => {
            eprint!("{error}");
            ExitCode::FAILURE
        }
    }
}
