use super::errors::{CliError, CliResult};
use super::format_report::FormatReport;
use super::test_report::TestReport;
use std::process::ExitCode;

/// Command result retained until the presentation layer selects a renderer.
pub(super) enum CommandReport {
    Plain(CommandOutcome),
    Test(TestReport),
    Format(FormatReport),
}

/// Rendered command output and status, independent of the process output boundary.
/// An unsuccessful report (test failures or formatting differences) need not
/// contain a CLI error.
#[derive(Debug, PartialEq, Eq)]
pub(super) struct CommandOutcome {
    stdout: String,
    errors: Vec<CliError>,
    ok: bool,
}

impl CommandOutcome {
    pub(super) fn report(stdout: String, ok: bool) -> Self {
        Self {
            stdout,
            errors: Vec::new(),
            ok,
        }
    }

    pub(super) fn success(stdout: String) -> Self {
        Self::report(stdout, true)
    }

    pub(super) fn record_error(&mut self, error: CliError) {
        self.errors.push(error);
        self.ok = false;
    }

    pub(super) fn from_result(result: CliResult<Self>) -> Self {
        match result {
            Ok(outcome) => outcome,
            Err(error) => {
                let mut outcome = Self::report(String::new(), false);
                outcome.record_error(error);
                outcome
            }
        }
    }

    pub(super) fn stdout(&self) -> &str {
        &self.stdout
    }

    pub(super) fn errors(&self) -> &[CliError] {
        &self.errors
    }

    pub(super) fn is_success(&self) -> bool {
        self.ok
    }

    pub(super) fn exit_code(&self) -> ExitCode {
        if self.is_success() {
            ExitCode::SUCCESS
        } else {
            ExitCode::FAILURE
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn successful_report_preserves_stdout() {
        let outcome = CommandOutcome::success("report\n".into());
        assert_eq!(outcome.stdout, "report\n");
        assert!(outcome.errors.is_empty());
        assert_eq!(outcome.exit_code(), ExitCode::SUCCESS);
    }

    #[test]
    fn unsuccessful_report_does_not_require_cli_errors() {
        let outcome = CommandOutcome::report("FAILED\n".into(), false);
        assert_eq!(outcome.stdout, "FAILED\n");
        assert!(outcome.errors.is_empty());
        assert_eq!(outcome.exit_code(), ExitCode::FAILURE);
    }

    #[test]
    fn errors_are_retained_in_order_without_discarding_stdout() {
        let mut outcome = CommandOutcome::success("partial report\n".into());
        outcome.record_error(CliError::usage("first"));
        outcome.record_error(CliError::usage("second"));
        assert_eq!(outcome.stdout, "partial report\n");
        assert_eq!(
            outcome.errors,
            vec![CliError::usage("first"), CliError::usage("second")]
        );
        assert_eq!(outcome.exit_code(), ExitCode::FAILURE);
    }

    #[test]
    fn fatal_error_has_no_stdout_and_fails() {
        let outcome = CommandOutcome::from_result(Err(CliError::usage("invalid")));
        assert!(outcome.stdout.is_empty());
        assert_eq!(outcome.errors, vec![CliError::usage("invalid")]);
        assert_eq!(outcome.exit_code(), ExitCode::FAILURE);
    }

    #[test]
    fn existing_report_is_not_modified() {
        let expected = CommandOutcome::report("report\n".into(), false);
        assert_eq!(
            CommandOutcome::from_result(Ok(CommandOutcome::report("report\n".into(), false))),
            expected
        );
    }
}
