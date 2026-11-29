use super::compiler::{compile_tests, TEST_EXPORT_PREFIX};
use super::diagnostics::{diagnostic, project_error, runtime_error};
use super::{help, host_capabilities, plural, FuelArgs};
use memobits_diagnostics::write_location;
use memobits_project::Project;
use memobits_runtime::HostCapability;
use std::{ffi::OsString, fmt::Write, fs, path::PathBuf};

/// Run every test export of `bytes` whose qualified name contains `filter`,
/// each in a fresh instance. Returns the report and whether all tests passed.
fn run_test_artifact(
    bytes: &[u8],
    filter: Option<&str>,
    options: &memobits_runtime::RunOptions,
    capabilities: &[HostCapability],
) -> Result<(String, bool), String> {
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
    let mut report = format!("running {}\n", plural(tests.len(), "test"));
    let mut failed = 0;
    for (name, export) in &tests {
        match memobits_runtime::run_with_capabilities(bytes, export, options, capabilities) {
            Ok(_) => {
                let _ = writeln!(report, "test {name} ... ok");
            }
            Err(error) => {
                failed += 1;
                let _ = writeln!(report, "test {name} ... FAILED");
                let mut detail = String::new();
                match &error {
                    memobits_runtime::RunError::Checked {
                        reason,
                        location: Some(location),
                    } => {
                        let _ = writeln!(detail, "{}", reason.message());
                        write_location(
                            &mut detail,
                            &location.file,
                            location.line as usize,
                            location.column as usize,
                            location.width as usize,
                            &location.text,
                        );
                    }
                    memobits_runtime::RunError::Checked { reason, .. } => {
                        let _ = writeln!(detail, "{}", reason.message());
                    }
                    other => {
                        let _ = writeln!(detail, "{other}");
                    }
                }
                for line in detail.lines() {
                    let _ = writeln!(report, "    {line}");
                }
            }
        }
    }
    let _ = writeln!(
        report,
        "\ntest result: {}. {} passed; {failed} failed; {} filtered out",
        if failed == 0 { "ok" } else { "FAILED" },
        tests.len() - failed,
        total - tests.len()
    );
    Ok((report, failed == 0))
}

/// `mb test`: returns the stdout report and whether the command succeeded.
/// Compile and usage errors are returned as `Err` (stderr, exit status 1).
pub(super) fn test_command(arguments: Vec<OsString>) -> Result<(String, bool), String> {
    let mut selected = None;
    let mut fuel = FuelArgs::default();
    let mut positional: Vec<String> = Vec::new();
    let mut args = arguments.into_iter();
    while let Some(arg) = args.next() {
        if arg == "--help" || arg == "-h" {
            if args.next().is_some() {
                return Err(diagnostic(4, "unexpected arguments after --help"));
            }
            return Ok((help(), true));
        }
        if fuel.take(&arg, &mut args)? {
            continue;
        }
        if arg == "--project" {
            if selected.is_some() {
                return Err(diagnostic(4, "--project may only be specified once"));
            }
            selected = Some(
                args.next()
                    .filter(|value| !value.is_empty() && !value.to_string_lossy().starts_with('-'))
                    .map(PathBuf::from)
                    .ok_or_else(|| diagnostic(4, "--project requires a manifest path"))?,
            );
            continue;
        }
        let text = arg.to_string_lossy().into_owned();
        if text.starts_with('-') && text != "-" {
            return Err(diagnostic(
                4,
                format!(
                    "unexpected test argument '{text}'; test accepts --project, --fuel, --no-fuel-limit and a FILTER"
                ),
            ));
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
        return Err(diagnostic(
            4,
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
        let bytes =
            fs::read(&wasm_path).map_err(|error| diagnostic(1, format!("{wasm_path}: {error}")))?;
        return run_test_artifact(&bytes, filter, &run_options, &capabilities);
    }
    let project = Project::load(".", selected.as_deref()).map_err(project_error)?;
    let (bytes, _) = compile_tests(&project)?;
    let capabilities = host_capabilities(Some(&project));
    run_test_artifact(&bytes, filter, &run_options, &capabilities)
}
