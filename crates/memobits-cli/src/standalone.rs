use super::args::{ensure_help_end, is_help};
use super::artifacts::read_text;
use super::errors::{CliError, CliResult};
use super::help;
use super::outcome::CommandOutcome;
use memobits_diagnostics::{render, Diagnostic, SourceFile, SourceId};
use std::{ffi::OsString, path::PathBuf};

fn source_error(diagnostics: Vec<Diagnostic>, source: SourceFile<'_>) -> CliError {
    CliError::source_diagnostics(diagnostics, |id| (source.id == id).then_some(source))
}

pub(super) fn source_command(
    command: OsString,
    mut args: impl Iterator<Item = OsString>,
) -> CliResult<CommandOutcome> {
    let path = args
        .next()
        .ok_or_else(|| CliError::usage("source command requires a source file"))?;
    if is_help(&path) {
        ensure_help_end(args.next().is_some())?;
        return Ok(CommandOutcome::success(help()));
    }
    if args.next().is_some() {
        return Err(CliError::usage(
            "source command accepts exactly one source file",
        ));
    }
    let path = PathBuf::from(path);
    let text = read_text(&path, path.display())?;
    let mut parsed = memobits_syntax::parse(SourceId(0), &text);
    let name = path.display().to_string();
    let source = SourceFile {
        id: SourceId(0),
        name: &name,
        text: &text,
    };
    for warning in &parsed.warnings {
        eprint!("{}", render(warning, Some(source)));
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
        return Err(source_error(parsed.diagnostics, source));
    }
    if command == "ownership" {
        let program =
            memobits_analysis::lower_module(&parsed.module, "standalone", &["source".into()])
                .map_err(|diagnostics| source_error(diagnostics, source))?;
        let diagnostics = memobits_ownership::check_ownership(&program);
        if !diagnostics.is_empty() {
            return Err(source_error(diagnostics, source));
        }
        let output = format!(
            "Ownership check passed: {} (supported moves, loans and aggregate access checked)\n",
            path.display()
        );
        return Ok(CommandOutcome::success(output));
    }
    if command == "analyze" {
        let output = format!(
            "Analysis passed: {} (standalone types and loop control checked; ownership not checked)\n",
            path.display()
        );
        return Ok(CommandOutcome::success(output));
    }
    let output = format!(
        "Syntax valid: {} ({} declarations; semantics not checked)\n",
        path.display(),
        parsed.module.items.len()
    );
    Ok(CommandOutcome::success(output))
}

#[cfg(test)]
mod tests {
    use super::*;
    use memobits_diagnostics::{Category, DiagnosticCode, Severity, Span};

    #[test]
    fn standalone_source_errors_preserve_source_and_rendering() {
        let source = SourceFile {
            id: SourceId(0),
            name: "native source.mb",
            text: "x",
        };
        let mut diagnostic = Diagnostic::new(
            DiagnosticCode::new(Category::Syntax, 1).unwrap(),
            Severity::Error,
            "invalid source",
        );
        diagnostic.span = Some(Span {
            source: source.id,
            start: 0,
            end: 1,
        });
        diagnostic = diagnostic.with_label(
            Span {
                source: SourceId(9),
                start: 0,
                end: 1,
            },
            "unknown source",
        );
        let expected = render(&diagnostic, Some(source));
        let error = source_error(vec![diagnostic], source);
        assert!(matches!(&error, CliError::Source(_)));
        assert_eq!(error.to_string(), expected);
    }

    #[test]
    fn missing_source_argument_remains_a_usage_error() {
        let error = source_command("syntax".into(), std::iter::empty()).unwrap_err();
        assert_eq!(
            error,
            CliError::usage("source command requires a source file")
        );
    }
}
