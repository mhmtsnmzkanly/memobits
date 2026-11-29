use super::errors::CliError;
use memobits_diagnostics::{
    render, render_with, write_location, Category, Diagnostic, DiagnosticCode, Severity, SourceFile,
};
use memobits_project::Error;

pub(super) fn diagnostic(number: u16, message: impl Into<String>) -> String {
    render(
        &Diagnostic::new(
            DiagnosticCode::new(Category::Project, number).expect("static PE code"),
            Severity::Error,
            message,
        ),
        None,
    )
}

pub(super) fn project_error(error: Error) -> CliError {
    CliError::project(error)
}

pub(super) fn render_in(
    diagnostic: &Diagnostic,
    resolution: &memobits_resolve::Resolution,
) -> String {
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
pub(super) fn print_warnings(warnings: &[Diagnostic], resolution: &memobits_resolve::Resolution) {
    for warning in warnings {
        eprint!("{}", render_in(warning, resolution));
    }
}

pub(super) fn render_source_diagnostics(
    diagnostics: &[Diagnostic],
    resolution: &memobits_resolve::Resolution,
) -> String {
    diagnostics
        .iter()
        .map(|diagnostic| render_in(diagnostic, resolution))
        .collect()
}

pub(super) fn source_error(
    diagnostics: Vec<Diagnostic>,
    resolution: &memobits_resolve::Resolution,
) -> CliError {
    CliError::source_diagnostics(diagnostics, |id| {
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

pub(super) fn runtime_error(error: memobits_runtime::RunError) -> CliError {
    CliError::runtime(error)
}

pub(super) fn render_runtime_error(error: &memobits_runtime::RunError) -> String {
    use memobits_runtime::RunError;
    let code = match error {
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
    let message = match error {
        RunError::FuelExhausted => format!(
            "{error}; raise the budget with --fuel N or run without a limit using --no-fuel-limit"
        ),
        _ => error.to_string(),
    };
    if let RunError::Checked {
        reason,
        location: Some(location),
    } = error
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
    let message = match error {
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
