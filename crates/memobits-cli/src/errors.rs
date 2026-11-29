use super::diagnostics::diagnostic;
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
    fn code(&self) -> u16 {
        match self {
            Self::Io => 1,
            Self::ManifestSyntax => 2,
            Self::Invalid => 3,
            Self::Build => 7,
        }
    }
}

/// CLI errors retain their meaning until the output boundary.
/// Rendered errors temporarily bridge command modules that still return text.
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
    Rendered(String),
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

    pub(super) fn rendered(message: String) -> Self {
        Self::Rendered(message)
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
            Self::Rendered(message) => f.write_str(message),
        }
    }
}

impl std::error::Error for CliError {}

// Temporary bridge for command modules not yet migrated to CliResult.
// Remove it once every command returns typed errors.
impl From<CliError> for String {
    fn from(error: CliError) -> Self {
        error.to_string()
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
        assert_eq!(String::from(error), diagnostic(4, message));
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
    fn rendered_errors_preserve_bytes_and_trailing_newlines() {
        let text = "error[PE001]: missing file\n";
        let error = CliError::rendered(text.to_owned());
        assert_eq!(error.to_string(), text);
        assert_eq!(String::from(error), text);
    }
}
