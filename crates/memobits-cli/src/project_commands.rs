use super::compiler::{
    backend_options, build_exports, compile_tests, compile_with_locations, is_type_export,
};
use super::diagnostics::{
    diagnostic, print_warnings, project_error, render_in, render_source_diagnostics,
};
use super::{component, default_build_output, help, plural, write_atomically};
use memobits_diagnostics::{Category, Diagnostic, DiagnosticCode, Severity};
use memobits_project::{DependencyKind, Project};
use memobits_resolve::{resolve, Target};
use std::{ffi::OsString, fmt::Write, path::PathBuf};

pub(super) fn project_command(
    command: OsString,
    mut args: impl Iterator<Item = OsString>,
) -> Result<String, String> {
    if command != "project"
        && command != "resolve"
        && command != "analyze-project"
        && command != "ownership-project"
        && command != "build"
        && command != "check"
    {
        return Err(diagnostic(
            4,
            format!(
                "unknown command '{}'; use mb --help",
                command.to_string_lossy()
            ),
        ));
    }
    let mut selected = None;
    let mut library = false;
    let mut tests = false;
    let mut component_output = false;
    let mut output = None;
    while let Some(arg) = args.next() {
        if arg == "--help" || arg == "-h" {
            if args.next().is_some() {
                return Err(diagnostic(4, "unexpected arguments after --help"));
            }
            return Ok(help());
        }
        if arg == "--lib"
            && (command == "resolve"
                || command == "analyze-project"
                || command == "ownership-project"
                || command == "build"
                || command == "check")
        {
            if library {
                return Err(diagnostic(4, "--lib may only be specified once"));
            }
            library = true;
            continue;
        }
        if arg == "--tests" && (command == "build" || command == "check") {
            if tests {
                return Err(diagnostic(4, "--tests may only be specified once"));
            }
            tests = true;
            continue;
        }
        if arg == "--component" && command == "build" {
            if component_output {
                return Err(diagnostic(4, "--component may only be specified once"));
            }
            component_output = true;
            continue;
        }
        if arg == "--output" && command == "build" {
            if output.is_some() {
                return Err(diagnostic(4, "--output may only be specified once"));
            }
            let value = args
                .next()
                .filter(|value| !value.is_empty() && !value.to_string_lossy().starts_with('-'))
                .ok_or_else(|| diagnostic(4, "--output requires a file path"))?;
            output = Some(PathBuf::from(value));
            continue;
        }
        if arg != "--project" {
            return Err(diagnostic(
                4,
                format!(
                    "unexpected argument '{}'; use mb --help",
                    arg.to_string_lossy()
                ),
            ));
        }
        if selected.is_some() {
            return Err(diagnostic(4, "--project may only be specified once"));
        }
        let value = args
            .next()
            .filter(|v| !v.is_empty() && !v.to_string_lossy().starts_with('-'))
            .ok_or_else(|| diagnostic(4, "--project requires a manifest path"))?;
        selected = Some(PathBuf::from(value));
    }
    if tests && library {
        return Err(diagnostic(4, "--tests cannot be combined with --lib"));
    }
    if component_output && tests {
        return Err(diagnostic(4, "--component cannot be combined with --tests"));
    }
    let project = Project::load(".", selected.as_deref()).map_err(project_error)?;
    if tests {
        let (bytes, count) = compile_tests(&project)?;
        if command == "check" {
            return Ok(format!(
                "Check passed: {}, {} bytes of Wasm validated; no artifact written\n",
                plural(count, "test"),
                bytes.len()
            ));
        }
        let output_path = output
            .unwrap_or_else(|| default_build_output(&project, false).with_file_name("tests.wasm"));
        write_atomically(&output_path, &bytes)?;
        return Ok(format!(
            "Built {}: {}, {} bytes\n",
            output_path.display(),
            plural(count, "test"),
            bytes.len()
        ));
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
                return Err(diagnostic(
                    6,
                    format!("type export '{alias}' is unsupported by the Wasm backend"),
                ));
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
            let program =
                memobits_analysis::lower_resolved(&project, &result).map_err(|diagnostics| {
                    diagnostics
                        .iter()
                        .map(|d| render_in(d, &result))
                        .collect::<String>()
                })?;
            result
                .diagnostics
                .extend(memobits_ownership::check_ownership(&program));
        }
        if (command == "build" || command == "check") && result.diagnostics.is_empty() {
            let program = memobits_analysis::lower_resolved(&project, &result)
                .map_err(|diagnostics| render_source_diagnostics(&diagnostics, &result))?;
            let exports = build_exports(&project, &result, &program, library)?;
            let options = backend_options(&project);
            let bytes = compile_with_locations(&program, &exports, &options, &result, library)?;
            let (bytes, export_count) = if component_output {
                let function = &program.functions[exports
                    .values()
                    .next()
                    .ok_or_else(|| diagnostic(6, "component requires an exported function"))?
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
                    render_source_diagnostics(&[diag], &result)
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
                return Ok(format!(
                    "Check passed: {} export(s), {} bytes of Wasm validated; no artifact written\n",
                    exports.len(),
                    bytes.len()
                ));
            }
            let output_path = output.clone().unwrap_or_else(|| {
                let path = default_build_output(&project, library);
                if component_output {
                    path.with_file_name(if library {
                        "library-component.wasm"
                    } else {
                        "component.wasm"
                    })
                } else {
                    path
                }
            });
            write_atomically(&output_path, &bytes)?;
            return Ok(format!(
                "Built {}: {} export(s), {} bytes\n",
                output_path.display(),
                export_count,
                bytes.len()
            ));
        }
        if !result.diagnostics.is_empty() {
            return Err(result
                .diagnostics
                .iter()
                .map(|d| render_in(d, &result))
                .collect::<String>());
        }
        let target_name = if library {
            "library exports"
        } else {
            "application entry"
        };
        if command == "analyze-project" {
            return Ok(format!("Project analysis passed: {target_name} ({} reachable modules; ownership not checked)\n", result.modules.len()));
        }
        if command == "ownership-project" {
            return Ok(format!("Ownership project check passed: {target_name} ({} reachable modules; supported moves, loans and aggregate access checked; complete language safety not established)\n", result.modules.len()));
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
        return Ok(output);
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
    Ok(output)
}
