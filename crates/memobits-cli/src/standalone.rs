use super::diagnostics::diagnostic;
use super::help;
use memobits_diagnostics::{render, SourceFile, SourceId};
use std::{ffi::OsString, path::PathBuf};

pub(super) fn source_command(
    command: OsString,
    mut args: impl Iterator<Item = OsString>,
) -> Result<String, String> {
    let path = args
        .next()
        .ok_or_else(|| diagnostic(4, "source command requires a source file"))?;
    if path == "--help" || path == "-h" {
        if args.next().is_some() {
            return Err(diagnostic(4, "unexpected arguments after --help"));
        }
        return Ok(help());
    }
    if args.next().is_some() {
        return Err(diagnostic(
            4,
            "source command accepts exactly one source file",
        ));
    }
    let path = PathBuf::from(path);
    let text = std::fs::read_to_string(&path)
        .map_err(|e| diagnostic(1, format!("{}: {e}", path.display())))?;
    let mut parsed = memobits_syntax::parse(SourceId(0), &text);
    {
        let name = path.display().to_string();
        let source = SourceFile {
            id: SourceId(0),
            name: &name,
            text: &text,
        };
        for warning in &parsed.warnings {
            eprint!("{}", render(warning, Some(source)));
        }
    }
    if command != "syntax" && parsed.diagnostics.is_empty() {
        parsed
            .diagnostics
            .extend(memobits_resolve::fold_standalone_constants(
                &mut parsed.module,
            ));
    }
    if command == "analyze" && parsed.diagnostics.is_empty() {
        parsed
            .diagnostics
            .extend(memobits_analysis::check_control_flow(&parsed.module));
        parsed
            .diagnostics
            .extend(memobits_analysis::check_types(&parsed.module));
    }
    if !parsed.diagnostics.is_empty() {
        let name = path.display().to_string();
        let source = SourceFile {
            id: SourceId(0),
            name: &name,
            text: &text,
        };
        return Err(parsed
            .diagnostics
            .iter()
            .map(|d| render(d, Some(source)))
            .collect::<String>());
    }
    if command == "ownership" {
        let program =
            memobits_analysis::lower_module(&parsed.module, "standalone", &["source".into()])
                .map_err(|diagnostics| {
                    let name = path.display().to_string();
                    let source = SourceFile {
                        id: SourceId(0),
                        name: &name,
                        text: &text,
                    };
                    diagnostics
                        .iter()
                        .map(|d| render(d, Some(source)))
                        .collect::<String>()
                })?;
        let diagnostics = memobits_ownership::check_ownership(&program);
        if !diagnostics.is_empty() {
            let name = path.display().to_string();
            let source = SourceFile {
                id: SourceId(0),
                name: &name,
                text: &text,
            };
            return Err(diagnostics
                .iter()
                .map(|d| render(d, Some(source)))
                .collect());
        }
        return Ok(format!(
            "Ownership check passed: {} (supported moves, loans and aggregate access checked)\n",
            path.display()
        ));
    }
    if command == "analyze" {
        return Ok(format!("Analysis passed: {} (standalone types and loop control checked; ownership not checked)\n", path.display()));
    }
    Ok(format!(
        "Syntax valid: {} ({} declarations; semantics not checked)\n",
        path.display(),
        parsed.module.items.len()
    ))
}
