use super::args::{ensure_help_end, is_help, set_flag, take_project, FuelArgs};
use super::artifacts::read_bytes;
use super::compiler::{compile_tests, TEST_EXPORT_PREFIX};
use super::diagnostics::{project_error, runtime_error};
use super::errors::{CliError, CliResult};
use super::external_sources::ExternalSourceBuilds;
use super::outcome::{CommandOutcome, CommandReport};
use super::test_report::TestReport;
use super::{help, host_capabilities};
use memobits_project::{PackageGraph, Project};
use memobits_runtime::HostCapability;
use std::ffi::OsString;

/// Run every test export of `bytes` whose qualified name contains `filter`,
/// each in a fresh instance, retaining the ordered results for presentation.
fn run_test_artifact(
    bytes: &[u8],
    filter: Option<&str>,
    options: &memobits_runtime::RunOptions,
    capabilities: &[HostCapability],
) -> CliResult<CommandReport> {
    let mut tests: Vec<(String, String)> = memobits_runtime::exported_functions(bytes)
        .map_err(runtime_error)?
        .into_iter()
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
        let failure =
            memobits_runtime::run_with_capabilities(bytes, &export, options, capabilities).err();
        report.record(name, failure);
    }
    Ok(CommandReport::Test(report))
}

/// `mb test`: returns the structured report, including unsuccessful test results.
/// Compile and usage errors are returned as `Err` (stderr, exit status 1).
pub(super) fn test_command(arguments: Vec<OsString>) -> CliResult<CommandReport> {
    let mut selected = None;
    let mut fuel = FuelArgs::default();
    let mut locked = false;
    let mut positional: Vec<String> = Vec::new();
    let mut args = arguments.into_iter();
    while let Some(arg) = args.next() {
        if is_help(&arg) {
            ensure_help_end(args.next().is_some())?;
            return Ok(CommandReport::Plain(CommandOutcome::success(help())));
        }
        if fuel.take(&arg, &mut args)? {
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
                "unexpected test argument '{text}'; test accepts --project, --locked, --fuel, --no-fuel-limit and a FILTER"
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
        let project = selected
            .as_deref()
            .map(|path| Project::load(".", Some(path)).map_err(project_error))
            .transpose()?;
        let capabilities = host_capabilities(project.as_ref());
        let bytes = read_bytes(&wasm_path)?;
        return run_test_artifact(&bytes, filter, &run_options, &capabilities);
    }
    let root_project = Project::load(".", selected.as_deref()).map_err(project_error)?;
    let _external_source_builds = ExternalSourceBuilds::prepare(&root_project)?;
    let graph = PackageGraph::load_with_external_source_artifacts(
        root_project,
        _external_source_builds.artifacts(),
    )
    .map_err(project_error)?;
    super::lockfile::validate(&graph, locked)?;
    let compilation = graph.compilation();
    let project = &compilation.project;
    let (bytes, _) = compile_tests(&compilation)?;
    let capabilities = host_capabilities(Some(&project));
    run_test_artifact(&bytes, filter, &run_options, &capabilities)
}
