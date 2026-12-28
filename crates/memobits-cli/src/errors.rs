use super::diagnostics::{diagnostic, render_runtime_error};
use memobits_diagnostics::{render_with, Diagnostic, SourceFile, SourceId};
use memobits_runtime::RunError;
use std::{fmt, io};

pub(super) type CliResult<T> = Result<T, CliError>;

#[derive(Debug, PartialEq, Eq)]
pub(super) enum ProjectErrorKind {
    Io,
    ManifestSyntax,
    Invalid,
    Build,
}

impl ProjectErrorKind {
    pub(super) fn code(&self) -> u16 {
        match self {
            Self::Io => 1,
            Self::ManifestSyntax => 2,
            Self::Invalid => 3,
            Self::Build => 7,
        }
    }
}

#[derive(Debug, PartialEq, Eq)]
struct OwnedSource {
    id: SourceId,
    name: String,
    text: String,
}

/// Owned diagnostic context, retained only for sources referenced by errors.
#[derive(Debug, PartialEq, Eq)]
pub(super) struct SourceDiagnostics {
    diagnostics: Vec<Diagnostic>,
    sources: Vec<OwnedSource>,
}

impl SourceDiagnostics {
    fn new<'a>(
        diagnostics: Vec<Diagnostic>,
        lookup: impl Fn(SourceId) -> Option<SourceFile<'a>>,
    ) -> Self {
        let mut sources: Vec<OwnedSource> = Vec::new();
        for diagnostic in &diagnostics {
            for span in diagnostic
                .span
                .into_iter()
                .chain(diagnostic.labels.iter().map(|label| label.span))
            {
                if sources.iter().any(|source| source.id == span.source) {
                    continue;
                }
                if let Some(source) = lookup(span.source) {
                    sources.push(OwnedSource {
                        id: source.id,
                        name: source.name.to_owned(),
                        text: source.text.to_owned(),
                    });
                }
            }
        }
        Self {
            diagnostics,
            sources,
        }
    }

    pub(super) fn diagnostics(&self) -> &[Diagnostic] {
        &self.diagnostics
    }

    pub(super) fn source(&self, id: SourceId) -> Option<SourceFile<'_>> {
        self.sources
            .iter()
            .find(|source| source.id == id)
            .map(|source| SourceFile {
                id: source.id,
                name: &source.name,
                text: &source.text,
            })
    }

    fn render(&self) -> String {
        self.diagnostics
            .iter()
            .map(|diagnostic| render_with(diagnostic, &|id| self.source(id)))
            .collect()
    }
}

/// CLI errors retain their meaning until the output boundary.
#[derive(Debug, PartialEq, Eq)]
pub(super) enum CliError {
    Usage(String),
    File {
        name: String,
        message: String,
    },
    Project {
        kind: ProjectErrorKind,
        message: String,
    },
    TemporaryOutput,
    Runtime(Box<RunError>),
    Export(String),
    Source(SourceDiagnostics),
    Formatter {
        name: String,
        message: String,
    },
}

impl From<memobits_runner::LoadError> for CliError {
    fn from(error: memobits_runner::LoadError) -> Self {
        use memobits_runner::LoadError::*;
        match error {
            File(name, e) => Self::file(name, e),
            Usage(s) => Self::usage(s),
            Export(s) => Self::export(s),
            Runtime(e) => Self::runtime(e),
        }
    }
}

impl CliError {
    pub(super) fn usage(message: impl Into<String>) -> Self {
        Self::Usage(message.into())
    }

    pub(super) fn file(name: impl fmt::Display, error: io::Error) -> Self {
        Self::File {
            name: name.to_string(),
            message: error.to_string(),
        }
    }

    pub(super) fn project(error: memobits_project::Error) -> Self {
        use memobits_project::Error;
        let kind = match &error {
            Error::Io { .. } => ProjectErrorKind::Io,
            Error::Toml(_) => ProjectErrorKind::ManifestSyntax,
            Error::Invalid(_) => ProjectErrorKind::Invalid,
            Error::Build(_) => ProjectErrorKind::Build,
        };
        Self::Project {
            kind,
            message: error.to_string(),
        }
    }

    pub(super) fn export(message: impl Into<String>) -> Self {
        Self::Export(message.into())
    }

    pub(super) fn source_diagnostics<'a>(
        diagnostics: Vec<Diagnostic>,
        lookup: impl Fn(SourceId) -> Option<SourceFile<'a>>,
    ) -> Self {
        Self::Source(SourceDiagnostics::new(diagnostics, lookup))
    }

    pub(super) fn runtime(error: RunError) -> Self {
        Self::Runtime(Box::new(error))
    }
}

impl fmt::Display for CliError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Usage(message) => f.write_str(&diagnostic(4, message.as_str())),
            Self::File { name, message } => {
                f.write_str(&diagnostic(1, format!("{name}: {message}")))
            }
            Self::Project { kind, message } => {
                f.write_str(&diagnostic(kind.code(), message.as_str()))
            }
            Self::TemporaryOutput => f.write_str(&diagnostic(
                1,
                "could not allocate a temporary build output",
            )),
            Self::Runtime(error) => f.write_str(&render_runtime_error(error)),
            Self::Export(message) => f.write_str(&diagnostic(6, message.as_str())),
            Self::Source(report) => f.write_str(&report.render()),
            Self::Formatter { name, message } => f.write_str(&diagnostic(
                8,
                format!("{name}: the formatter could not format this file safely ({message}); it was left unchanged"),
            )),
        }
    }
}

impl std::error::Error for CliError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::Runtime(error) => Some(error.as_ref()),
            _ => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn usage_errors_preserve_legacy_rendering() {
        let message = "--project requires a manifest path";
        let error = CliError::usage(message);
        assert_eq!(error, CliError::Usage(message.to_owned()));
        assert_eq!(error.to_string(), diagnostic(4, message));
    }

    #[test]
    fn file_errors_keep_the_display_name_and_message() {
        let error = CliError::file(
            "custom/path.mb",
            io::Error::new(io::ErrorKind::NotFound, "missing"),
        );
        assert_eq!(
            error,
            CliError::File {
                name: "custom/path.mb".to_owned(),
                message: "missing".to_owned(),
            }
        );
        assert_eq!(error.to_string(), diagnostic(1, "custom/path.mb: missing"));
    }

    #[test]
    fn project_errors_keep_the_original_codes_and_messages() {
        use memobits_project::{Error, Manifest};
        let cases = [
            (
                Error::Io {
                    path: "project.toml".into(),
                    source: io::Error::new(io::ErrorKind::NotFound, "missing"),
                },
                ProjectErrorKind::Io,
                1,
            ),
            (
                Manifest::parse("[").unwrap_err(),
                ProjectErrorKind::ManifestSyntax,
                2,
            ),
            (
                Error::Invalid("invalid manifest".to_owned()),
                ProjectErrorKind::Invalid,
                3,
            ),
            (
                Error::Build("invalid build setting".to_owned()),
                ProjectErrorKind::Build,
                7,
            ),
        ];
        for (source, kind, code) in cases {
            let message = source.to_string();
            let error = CliError::project(source);
            assert_eq!(
                error,
                CliError::Project {
                    kind,
                    message: message.clone(),
                }
            );
            assert_eq!(error.to_string(), diagnostic(code, message));
        }
    }

    #[test]
    fn temporary_output_error_keeps_the_legacy_message() {
        assert_eq!(
            CliError::TemporaryOutput.to_string(),
            diagnostic(1, "could not allocate a temporary build output")
        );
    }

    #[test]
    fn runtime_errors_keep_the_original_codes_and_details() {
        use memobits_runtime::TrapReason;

        let cases = [
            (RunError::Validate("bad module".into()), "RE001"),
            (
                RunError::UnsupportedImport {
                    module: "host".into(),
                    name: "write".into(),
                },
                "RE002",
            ),
            (RunError::Instantiate("bad instance".into()), "RE003"),
            (RunError::MissingExport("main".into()), "RE004"),
            (RunError::Signature("bad signature".into()), "RE005"),
            (RunError::FuelExhausted, "RE006"),
            (RunError::Trap("guest trap".into()), "RE007"),
            (RunError::StackOverflow, "RE008"),
            (RunError::EntryAbi("bad adapter".into()), "RE009"),
            (
                RunError::Checked {
                    reason: TrapReason::AddOverflow,
                    location: None,
                },
                "RE007",
            ),
        ];
        for (source, code) in cases {
            let error = CliError::runtime(source.clone());
            assert_eq!(error, CliError::Runtime(Box::new(source.clone())));
            let text = error.to_string();
            assert!(text.starts_with(&format!("error[{code}]: ")), "{text}");
            assert_eq!(text, render_runtime_error(&source));
            assert!(std::error::Error::source(&error).is_some());
        }
    }

    #[test]
    fn runtime_errors_preserve_fuel_guidance_and_source_locations() {
        use memobits_runtime::{SourceLocation, TrapReason};

        let fuel = CliError::runtime(RunError::FuelExhausted).to_string();
        assert_eq!(
            fuel,
            "error[RE006]: WebAssembly execution fuel exhausted; raise the budget with --fuel N or run without a limit using --no-fuel-limit\n"
        );
        let source = RunError::Checked {
            reason: TrapReason::AddOverflow,
            location: Some(SourceLocation {
                file: "src/app.mb".into(),
                line: 2,
                column: 5,
                width: 1,
                text: "    x + 1".into(),
            }),
        };
        let text = CliError::runtime(source.clone()).to_string();
        assert_eq!(text, render_runtime_error(&source));
        assert!(text.starts_with("error[RE007]: integer overflow in addition\n"));
        assert!(text.contains("src/app.mb:2:5"));
        assert!(text.contains("x + 1"));
        assert!(text.contains('^'));
    }

    #[test]
    fn source_diagnostics_preserve_order_labels_help_and_missing_sources() {
        use memobits_diagnostics::{Category, DiagnosticCode, Severity, Span};

        let first = SourceId(1);
        let second = SourceId(2);
        let missing = SourceId(3);
        let span = |source| Span {
            source,
            start: 0,
            end: 1,
        };
        let mut diagnostic = Diagnostic::new(
            DiagnosticCode::new(Category::Borrow, 1).unwrap(),
            Severity::Error,
            "conflict",
        );
        diagnostic.span = Some(span(first));
        diagnostic.help = Some("change the borrow".into());
        diagnostic = diagnostic
            .with_label(span(second), "other declaration")
            .with_label(span(missing), "missing source");
        let diagnostics = vec![diagnostic.clone(), diagnostic];
        let lookup = |id| match id {
            SourceId(1) => Some(SourceFile {
                id,
                name: "first.mb",
                text: "a",
            }),
            SourceId(2) => Some(SourceFile {
                id,
                name: "second.mb",
                text: "b",
            }),
            _ => None,
        };
        let expected: String = diagnostics
            .iter()
            .map(|diagnostic| render_with(diagnostic, &lookup))
            .collect();
        let error = CliError::source_diagnostics(diagnostics.clone(), lookup);
        let CliError::Source(report) = &error else {
            panic!("expected source diagnostics");
        };
        assert_eq!(report.diagnostics, diagnostics);
        assert_eq!(report.sources.len(), 2);
        assert_eq!(error.to_string(), expected);
    }

    #[test]
    fn formatter_errors_keep_pe008_and_safety_guidance() {
        let error = CliError::Formatter {
            name: "source.mb".to_owned(),
            message: "round trip mismatch".to_owned(),
        };
        assert_eq!(
            error.to_string(),
            "error[PE008]: source.mb: the formatter could not format this file safely (round trip mismatch); it was left unchanged\n"
        );
    }

    #[test]
    fn export_errors_keep_pe006() {
        let error = CliError::export("missing export");
        assert_eq!(error.to_string(), diagnostic(6, "missing export"));
    }
}
