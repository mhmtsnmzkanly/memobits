use super::args::{ensure_help_end, is_help, set_flag, take_project, FuelArgs};
use super::compiler::{compile_tests, TEST_EXPORT_PREFIX};
use super::diagnostics::{project_error, runtime_error};
use super::errors::{CliError, CliResult};
use super::external_sources::PreparedGraph;
use super::help;
use super::outcome::{CommandOutcome, CommandReport};
use super::permissions::Grants;
use super::test_report::TestReport;
use memobits_project::Project;
use memobits_runtime::Host;
use std::ffi::OsString;

/// Run every test export of `bytes` whose qualified name contains `filter`,
/// each in a fresh instance, retaining the ordered results for presentation.
fn run_test_artifact(
    bytes: &[u8],
    filter: Option<&str>,
    options: &memobits_runtime::RunOptions,
    capabilities: &Host,
) -> CliResult<CommandReport> {
    let mut prepared =
        memobits_runtime::PreparedCore::new(bytes, options).map_err(runtime_error)?;
    let mut tests: Vec<(String, String)> = prepared
        .exported_functions()
        .iter()
        .filter_map(|export| {
            export
                .strip_prefix(TEST_EXPORT_PREFIX)
                .map(|name| (name.to_owned(), export.clone()))
        })
        .collect();
    tests.sort();
    let total = tests.len();
    tests.retain(|(name, _)| filter.is_none_or(|filter| name.contains(filter)));
    let mut report = TestReport::new(total - tests.len());
    for (name, export) in tests {
        let failure = prepared.run_with_host(&export, capabilities).err();
        report.record(name, failure);
    }
    Ok(CommandReport::Test(report))
}

/// `mb test`: returns the structured report, including unsuccessful test results.
/// Compile and usage errors are returned as `Err` (stderr, exit status 1).
pub(super) fn test_command(arguments: Vec<OsString>) -> CliResult<CommandReport> {
    let mut selected = None;
    let mut fuel = FuelArgs::default();
    let mut grants = Grants::default();
    let mut host = None;
    let mut locked = false;
    let mut debug = None;
    let mut positional: Vec<String> = Vec::new();
    let mut args = arguments.into_iter();
    while let Some(arg) = args.next() {
        if is_help(&arg) {
            ensure_help_end(args.next().is_some())?;
            return Ok(CommandReport::Plain(CommandOutcome::success(help())));
        }
        if grants.take(&arg, &mut args)? || fuel.take(&arg, &mut args)? {
            continue;
        }
        if arg == "--debug-file" {
            super::args::take_debug_file(&mut debug, &mut args)?;
            continue;
        }
        if arg == "--host" {
            super::args::take_host(&mut host, &mut args)?;
            continue;
        }
        if arg == "--locked" {
            set_flag(&mut locked, "--locked")?;
            continue;
        }
        if arg == "--project" {
            take_project(&mut selected, &mut args)?;
            continue;
        }
        let text = arg.to_string_lossy().into_owned();
        if text.starts_with('-') && text != "-" {
            return Err(CliError::usage(format!(
                "unexpected test argument '{text}'; test accepts --project, --host, --allow, --allow-env, --allow-cwd, --allow-read, --allow-write, --, --locked, --fuel, --no-fuel-limit and a FILTER"
            )));
        }
        positional.push(text);
    }
    let run_options = fuel.options()?;
    let artifact = positional
        .first()
        .filter(|first| first.ends_with(".wasm"))
        .cloned();
    let filter_index = usize::from(artifact.is_some());
    if positional.len() > filter_index + 1 {
        return Err(CliError::usage(
            "test accepts at most one FILTER (after an optional FILE.wasm)",
        ));
    }
    let filter = positional.get(filter_index).map(String::as_str);
    if let Some(wasm_path) = artifact {
        if host.is_some() || locked {
            return Err(CliError::usage(
                "--host and --locked apply only to source targets",
            ));
        }
        let project = selected
            .as_deref()
            .map(|path| Project::load(".", Some(path)).map_err(project_error))
            .transpose()?;
        let (bytes, header) = memobits_runner::load_with_debug(
            std::path::Path::new(&wasm_path),
            true,
            debug.as_deref(),
        )?;
        let capabilities = grants.resolve(project.as_ref(), header.as_ref())?;
        return run_test_artifact(&bytes, filter, &run_options, &capabilities);
    }
    if debug.is_some() {
        return Err(CliError::usage(
            "--debug-file requires a Wasm test artifact",
        ));
    }
    let (root_project, web) = crate::web_project::resolve(
        std::path::Path::new("."),
        selected.as_deref(),
        host.as_deref(),
    )
    .map_err(project_error)?;
    let graph = PreparedGraph::load(root_project, Some(locked))?;
    let mut compilation = graph.compilation();
    super::artifacts::include_external_dependency_closures(&mut compilation.binary_artifacts)?;
    let project = &compilation.project;
    let (bytes, _) = compile_tests(&compilation, true, false, false)?;
    let target = crate::web_project::test_target(project, web, &bytes)?;
    let capabilities = grants.resolve(Some(&target), None)?;
    run_test_artifact(&bytes, filter, &run_options, &capabilities)
}
