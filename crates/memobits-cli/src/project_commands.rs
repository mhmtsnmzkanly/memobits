use super::args::{ensure_help_end, ensure_unique, is_help, set_flag, take_project, take_value};
use super::artifacts::{default_build_output, default_test_output, write_atomically};
use super::compiler::{
    backend_options, build_exports, compile_tests, compile_with_locations, is_type_export,
};
use super::diagnostics::{print_warnings, project_error, source_error};
use super::errors::{CliError, CliResult};
use super::outcome::CommandOutcome;
use super::{component, help, plural};
use memobits_diagnostics::{Category, Diagnostic, DiagnosticCode, Severity};
use memobits_project::{DependencyKind, Project};
use memobits_resolve::{resolve, Target};
use std::{ffi::OsString, fmt::Write, path::PathBuf};

pub(super) fn project_command(
    command: OsString,
    mut args: impl Iterator<Item = OsString>,
) -> CliResult<CommandOutcome> {
    if command != "project"
        && command != "resolve"
        && command != "analyze-project"
        && command != "ownership-project"
        && command != "build"
        && command != "check"
    {
        return Err(CliError::usage(format!(
            "unknown command '{}'; use mb --help",
            command.to_string_lossy()
        )));
    }
    let mut selected = None;
    let mut library = false;
    let mut tests = false;
    let mut component_output = false;
    let mut output = None;
    while let Some(arg) = args.next() {
        if is_help(&arg) {
            ensure_help_end(args.next().is_some())?;
            return Ok(CommandOutcome::success(help()));
        }
        if arg == "--lib"
            && (command == "resolve"
                || command == "analyze-project"
                || command == "ownership-project"
                || command == "build"
                || command == "check")
        {
            set_flag(&mut library, "--lib")?;
            continue;
        }
        if arg == "--tests" && (command == "build" || command == "check") {
            set_flag(&mut tests, "--tests")?;
            continue;
        }
        if arg == "--component" && command == "build" {
            set_flag(&mut component_output, "--component")?;
            continue;
        }
        if arg == "--output" && command == "build" {
            ensure_unique(output.is_some(), "--output")?;
            let value = take_value(&mut args, "--output requires a file path")?;
            output = Some(PathBuf::from(value));
            continue;
        }
        if arg != "--project" {
            return Err(CliError::usage(format!(
                "unexpected argument '{}'; use mb --help",
                arg.to_string_lossy()
            )));
        }
        take_project(&mut selected, &mut args)?;
    }
    if tests && library {
        return Err(CliError::usage("--tests cannot be combined with --lib"));
    }
    if component_output && tests {
        return Err(CliError::usage(
            "--component cannot be combined with --tests",
        ));
    }
    let project = Project::load(".", selected.as_deref()).map_err(project_error)?;
    if tests {
        let (bytes, count) = compile_tests(&project)?;
        if command == "check" {
            let output = format!(
                "Check passed: {}, {} bytes of Wasm validated; no artifact written\n",
                plural(count, "test"),
                bytes.len()
            );
            return Ok(CommandOutcome::success(output));
        }
        let output_path = output.unwrap_or_else(|| default_test_output(&project));
        write_atomically(&output_path, &bytes)?;
        let output = format!(
            "Built {}: {}, {} bytes\n",
            output_path.display(),
            plural(count, "test"),
            bytes.len()
        );
        return Ok(CommandOutcome::success(output));
    }
    if command == "resolve"
        || command == "analyze-project"
        || command == "ownership-project"
        || command == "build"
        || command == "check"
    {
        let target = if library {
            Target::Library
        } else {
            Target::Application
        };
        let mut result = resolve(&project, target);
        print_warnings(&result.warnings, &result);
        if (command == "build" || command == "check") && result.diagnostics.is_empty() && library {
            if let Some((alias, _target)) = project
                .manifest
                .export
                .iter()
                .find(|(_, target)| is_type_export(&result, target))
            {
                return Err(CliError::export(format!(
                    "type export '{alias}' is unsupported by the Wasm backend"
                )));
            }
        }
        if command == "analyze-project" && result.diagnostics.is_empty() {
            let mut diagnostics = memobits_analysis::check_resolved_types(&project, &result);
            for module in result.modules.values() {
                diagnostics.extend(memobits_analysis::check_control_flow(&module.syntax));
            }
            result.diagnostics.extend(diagnostics);
        }
        if command == "ownership-project" && result.diagnostics.is_empty() {
            let program = memobits_analysis::lower_resolved(&project, &result)
                .map_err(|diagnostics| source_error(diagnostics, &result))?;
            result
                .diagnostics
                .extend(memobits_ownership::check_ownership(&program));
        }
        if (command == "build" || command == "check") && result.diagnostics.is_empty() {
            let program = memobits_analysis::lower_resolved(&project, &result)
                .map_err(|diagnostics| source_error(diagnostics, &result))?;
            let exports = build_exports(&project, &result, &program, library)?;
            let options = backend_options(&project);
            let bytes = compile_with_locations(&program, &exports, &options, &result, library)?;
            let (bytes, export_count) = if component_output {
                let function = &program.functions[exports
                    .values()
                    .next()
                    .ok_or_else(|| CliError::export("component requires an exported function"))?
                    .0 as usize];
                let component_error = |error: component::ComponentError| {
                    let mut diag = Diagnostic::new(
                        DiagnosticCode::new(Category::Project, 6).expect("static PE code"),
                        Severity::Error,
                        error.message,
                    );
                    diag.span = Some(error.spans.first().copied().unwrap_or(function.span));
                    for span in error.spans.iter().skip(1) {
                        diag = diag.with_label(*span, "other conflicting declaration");
                    }
                    source_error(vec![diag], &result)
                };
                component::encode(&bytes, &program, &exports, library).map_err(component_error)?
            } else {
                (bytes, exports.len())
            };
            if command == "check" {
                // `check` covers the whole project: every module (reachable
                // from the roots or not) and every test. `build` only
                // compiles what the root reaches and ignores tests.
                compile_tests(&project)?;
            }
            if command == "check" {
                let output = format!(
                    "Check passed: {} export(s), {} bytes of Wasm validated; no artifact written\n",
                    exports.len(),
                    bytes.len()
                );
                return Ok(CommandOutcome::success(output));
            }
            let output_path = output
                .clone()
                .unwrap_or_else(|| default_build_output(&project, library, component_output));
            write_atomically(&output_path, &bytes)?;
            let output = format!(
                "Built {}: {} export(s), {} bytes\n",
                output_path.display(),
                export_count,
                bytes.len()
            );
            return Ok(CommandOutcome::success(output));
        }
        if !result.diagnostics.is_empty() {
            return Err(source_error(result.diagnostics.clone(), &result));
        }
        let target_name = if library {
            "library exports"
        } else {
            "application entry"
        };
        if command == "analyze-project" {
            let output = format!("Project analysis passed: {target_name} ({} reachable modules; ownership not checked)\n", result.modules.len());
            return Ok(CommandOutcome::success(output));
        }
        if command == "ownership-project" {
            let output = format!("Ownership project check passed: {target_name} ({} reachable modules; supported moves, loans and aggregate access checked; complete language safety not established)\n", result.modules.len());
            return Ok(CommandOutcome::success(output));
        }
        let mut output = format!(
            "Resolved {target_name}: {} reachable module(s) (names checked; further semantics, types, and ownership not checked)\n",
            result.modules.len()
        );
        for (name, module) in result.modules {
            let relative = module
                .path
                .strip_prefix(&project.source_root)
                .unwrap_or(&module.path);
            let _ = writeln!(output, "  {name} -> {}", relative.display());
        }
        return Ok(CommandOutcome::success(output));
    }
    let manifest = &project.manifest;
    let mut output = format!(
        "Manifest: {}\nPackage: {}\n",
        project.manifest_path.display(),
        manifest.package.name
    );
    if let Some(host) = &manifest.host {
        let _ = writeln!(
            output,
            "Host profile: {}{}",
            host.profile.as_deref().unwrap_or("<missing>"),
            if host.imports.is_empty() {
                " (import-free)"
            } else {
                ""
            }
        );
        for import in &host.imports {
            let _ = writeln!(
                output,
                "  import {}.{}({:?}) -> {:?}",
                import.module, import.name, import.params, import.result
            );
        }
    }
    if let Some(version) = &manifest.package.version {
        let _ = writeln!(output, "Version: {version}");
    }
    if let Some(entry) = &manifest.package.entry {
        let _ = writeln!(output, "Entry: {entry}");
    }
    let _ = writeln!(output, "Source root: {}", project.source_root.display());
    for (title, entries) in [
        ("Exports", &manifest.export),
        ("Prelude", &manifest.prelude),
    ] {
        let _ = writeln!(output, "{title} ({}):", entries.len());
        for (alias, target) in entries {
            let _ = writeln!(output, "  {alias} -> {target}");
        }
    }
    let _ = writeln!(output, "Dependencies ({}):", manifest.dependencies.len());
    for (name, dependency) in &manifest.dependencies {
        let kind = match dependency.kind {
            DependencyKind::Source => "source",
            DependencyKind::Binary => "binary",
        };
        let _ = writeln!(
            output,
            "  {name}: type={kind}, src={:?}, import={:?}, external={}",
            dependency.src, dependency.import, dependency.external
        );
    }
    let _ = writeln!(output, "Modules ({}):", project.modules.len());
    for module in &project.modules {
        let relative = module
            .path
            .strip_prefix(&project.source_root)
            .unwrap_or(&module.path);
        let _ = writeln!(output, "  {} -> {}", module.name, relative.display());
    }
    Ok(CommandOutcome::success(output))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn project_argument_conflicts_remain_typed_usage_errors() {
        for (flags, message) in [
            (
                ["--tests", "--lib"],
                "--tests cannot be combined with --lib",
            ),
            (
                ["--component", "--tests"],
                "--component cannot be combined with --tests",
            ),
        ] {
            let error =
                project_command("build".into(), flags.into_iter().map(OsString::from)).unwrap_err();
            assert_eq!(error, CliError::usage(message));
        }
    }
}
