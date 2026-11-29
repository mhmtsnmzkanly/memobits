use super::diagnostics::diagnostic;
use std::fmt;

pub(super) type CliResult<T> = Result<T, CliError>;

/// CLI errors retain their meaning until the output boundary.
/// Rendered errors temporarily bridge command modules that still return text.
#[derive(Debug, PartialEq, Eq)]
pub(super) enum CliError {
    Usage(String),
    Rendered(String),
}

impl CliError {
    pub(super) fn usage(message: impl Into<String>) -> Self {
        Self::Usage(message.into())
    }

    pub(super) fn rendered(message: String) -> Self {
        Self::Rendered(message)
    }
}

impl fmt::Display for CliError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Usage(message) => f.write_str(&diagnostic(4, message.as_str())),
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
    fn rendered_errors_preserve_bytes_and_trailing_newlines() {
        let text = "error[PE001]: missing file\n";
        let error = CliError::rendered(text.to_owned());
        assert_eq!(error.to_string(), text);
        assert_eq!(String::from(error), text);
    }
}
