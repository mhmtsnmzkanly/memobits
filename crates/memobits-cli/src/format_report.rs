use super::errors::CliError;
use super::outcome::CommandOutcome;
use std::fmt::Write;

/// Result of processing a single file, before terminal presentation.
pub(super) enum FileOutcome {
    Unchanged,
    Changed {
        name: String,
        removed: usize,
        added: usize,
    },
    WriteFailed(CliError),
    Failed(CliError),
}

/// Ordered formatting results. Failed writes count as changed files, just
/// as in the original formatter summary.
pub(super) struct FormatReport {
    check: bool,
    files: Vec<FileOutcome>,
}

impl FormatReport {
    pub(super) fn new(check: bool) -> Self {
        Self {
            check,
            files: Vec::new(),
        }
    }

    pub(super) fn record(&mut self, file: FileOutcome) {
        self.files.push(file);
    }

    pub(super) fn into_outcome(self) -> CommandOutcome {
        let mut stdout = String::new();
        let mut errors = Vec::new();
        let (mut changed, mut unchanged) = (0usize, 0usize);
        for file in self.files {
            match file {
                FileOutcome::Unchanged => unchanged += 1,
                FileOutcome::Changed {
                    name,
                    removed,
                    added,
                } => {
                    changed += 1;
                    if self.check {
                        let _ = writeln!(
                            stdout,
                            "would reformat {name} (-{removed} +{added} lines)"
                        );
                    } else {
                        let _ = writeln!(
                            stdout,
                            "formatted {name} (-{removed} +{added} lines)"
                        );
                    }
                }
                FileOutcome::WriteFailed(error) => {
                    changed += 1;
                    errors.push(error);
                }
                FileOutcome::Failed(error) => errors.push(error),
            }
        }
        let _ = if self.check {
            writeln!(
                stdout,
                "fmt: {changed} file(s) would be reformatted, {unchanged} already formatted"
            )
        } else {
            writeln!(
                stdout,
                "fmt: {changed} file(s) reformatted, {unchanged} unchanged"
            )
        };
        let mut outcome = CommandOutcome::report(stdout, !self.check || changed == 0);
        for error in errors {
            outcome.record_error(error);
        }
        outcome
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::process::ExitCode;

    fn changed(name: &str) -> FileOutcome {
        FileOutcome::Changed {
            name: name.to_owned(),
            removed: 1,
            added: 2,
        }
    }

    #[test]
    fn empty_report_preserves_both_summary_modes() {
        for (check, expected) in [
            (false, "fmt: 0 file(s) reformatted, 0 unchanged\n"),
            (
                true,
                "fmt: 0 file(s) would be reformatted, 0 already formatted\n",
            ),
        ] {
            let outcome = FormatReport::new(check).into_outcome();
            assert_eq!(stdout, expected);
            assert_eq!(outcome.exit_code(), ExitCode::SUCCESS);
            assert!(outcome.errors().is_empty());
        }
    }

    #[test]
    fn unchanged_files_succeed_in_check_mode() {
        let mut report = FormatReport::new(true);
        report.record(FileOutcome::Unchanged);
        let outcome = report.into_outcome();
        assert_eq!(
            stdout,
            "fmt: 0 file(s) would be reformatted, 1 already formatted\n"
        );
        assert_eq!(outcome.exit_code(), ExitCode::SUCCESS);
        assert!(outcome.errors().is_empty());
    }

    #[test]
    fn check_differences_fail_without_cli_errors() {
        let mut report = FormatReport::new(true);
        report.record(changed("src/app.mb"));
        report.record(FileOutcome::Unchanged);
        let outcome = report.into_outcome();
        assert_eq!(
            stdout,
            "would reformat src/app.mb (-1 +2 lines)\nfmt: 1 file(s) would be reformatted, 1 already formatted\n"
        );
        assert_eq!(outcome.exit_code(), ExitCode::FAILURE);
        assert!(outcome.errors().is_empty());
    }

    #[test]
    fn successful_writes_keep_input_order() {
        let mut report = FormatReport::new(false);
        report.record(changed("second.mb"));
        report.record(FileOutcome::Unchanged);
        report.record(changed("first.mb"));
        let outcome = report.into_outcome();
        assert_eq!(
            stdout,
            "formatted second.mb (-1 +2 lines)\nformatted first.mb (-1 +2 lines)\nfmt: 2 file(s) reformatted, 1 unchanged\n"
        );
        assert_eq!(outcome.exit_code(), ExitCode::SUCCESS);
        assert!(outcome.errors().is_empty());
    }

    #[test]
    fn failures_keep_order_and_failed_writes_count_as_changed() {
        let mut report = FormatReport::new(false);
        report.record(FileOutcome::Failed(CliError::usage("read error")));
        report.record(changed("good.mb"));
        report.record(FileOutcome::WriteFailed(CliError::usage("write error")));
        report.record(FileOutcome::Unchanged);
        report.record(FileOutcome::Failed(CliError::usage("syntax error")));
        let outcome = report.into_outcome();
        assert_eq!(
            stdout,
            "formatted good.mb (-1 +2 lines)\nfmt: 2 file(s) reformatted, 1 unchanged\n"
        );
        assert_eq!(
            outcome.errors(),
            &[
                CliError::usage("read error"),
                CliError::usage("write error"),
                CliError::usage("syntax error"),
            ]
        );
        assert_eq!(outcome.exit_code(), ExitCode::FAILURE);
    }
}
