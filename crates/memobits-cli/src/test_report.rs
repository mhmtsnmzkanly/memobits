use super::outcome::CommandOutcome;
use super::plural;
use memobits_diagnostics::write_location;
use memobits_runtime::RunError;
use std::fmt::Write;

struct TestCase {
    name: String,
    failure: Option<RunError>,
}

/// Ordered test results, independent of terminal presentation.
pub(super) struct TestReport {
    cases: Vec<TestCase>,
    filtered_out: usize,
}

impl TestReport {
    pub(super) fn new(filtered_out: usize) -> Self {
        Self {
            cases: Vec::new(),
            filtered_out,
        }
    }

    pub(super) fn record(&mut self, name: String, failure: Option<RunError>) {
        self.cases.push(TestCase { name, failure });
    }

    pub(super) fn into_outcome(self) -> CommandOutcome {
        let mut report = format!("running {}\n", plural(self.cases.len(), "test"));
        let mut failed = 0;
        for case in &self.cases {
            let name = &case.name;
            match &case.failure {
                None => {
                    let _ = writeln!(report, "test {name} ... ok");
                }
                Some(error) => {
                    failed += 1;
                    let _ = writeln!(report, "test {name} ... FAILED");
                    let mut detail = String::new();
                    match error {
                        RunError::Checked {
                            reason,
                            location: Some(location),
                        } => {
                            let _ = writeln!(detail, "{}", reason.message());
                            write_location(
                                &mut detail,
                                &location.file,
                                location.line as usize,
                                location.column as usize,
                                location.width as usize,
                                &location.text,
                            );
                        }
                        RunError::Checked { reason, .. } => {
                            let _ = writeln!(detail, "{}", reason.message());
                        }
                        other => {
                            let _ = writeln!(detail, "{other}");
                        }
                    }
                    for line in detail.lines() {
                        let _ = writeln!(report, "    {line}");
                    }
                }
            }
        }
        let _ = writeln!(
            report,
            "\ntest result: {}. {} passed; {failed} failed; {} filtered out",
            if failed == 0 { "ok" } else { "FAILED" },
            self.cases.len() - failed,
            self.filtered_out
        );
        CommandOutcome::report(report, failed == 0)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use memobits_runtime::{SourceLocation, TrapReason};

    #[test]
    fn empty_report_preserves_success_and_filtered_count() {
        let outcome = TestReport::new(3).into_outcome();
        assert_eq!(
            outcome.stdout(),
            "running 0 tests\n\ntest result: ok. 0 passed; 0 failed; 3 filtered out\n"
        );
        assert!(outcome.is_success());
        assert!(outcome.errors().is_empty());
    }

    #[test]
    fn single_success_preserves_singular_heading() {
        let mut report = TestReport::new(0);
        report.record("app::one".into(), None);
        let outcome = report.into_outcome();
        assert_eq!(
            outcome.stdout(),
            "running 1 test\ntest app::one ... ok\n\ntest result: ok. 1 passed; 0 failed; 0 filtered out\n"
        );
        assert!(outcome.is_success());
        assert!(outcome.errors().is_empty());
    }

    #[test]
    fn mixed_results_preserve_order_and_stdout_failure_details() {
        let mut report = TestReport::new(2);
        report.record("app::a".into(), None);
        report.record(
            "app::b".into(),
            Some(RunError::Checked {
                reason: TrapReason::AddOverflow,
                location: None,
            }),
        );
        report.record("app::c".into(), None);
        let outcome = report.into_outcome();
        assert_eq!(
            outcome.stdout(),
            "running 3 tests\ntest app::a ... ok\ntest app::b ... FAILED\n    integer overflow in addition\ntest app::c ... ok\n\ntest result: FAILED. 2 passed; 1 failed; 2 filtered out\n"
        );
        assert!(!outcome.is_success());
        assert!(outcome.errors().is_empty());
    }

    #[test]
    fn checked_failure_preserves_indented_source_location() {
        let mut report = TestReport::new(0);
        report.record(
            "app::bad".into(),
            Some(RunError::Checked {
                reason: TrapReason::AddOverflow,
                location: Some(SourceLocation {
                    file: "src/app.mb".into(),
                    line: 2,
                    column: 5,
                    width: 1,
                    text: "    x + 1".into(),
                }),
            }),
        );
        let outcome = report.into_outcome();
        let mut detail = String::from("integer overflow in addition\n");
        write_location(&mut detail, "src/app.mb", 2, 5, 1, "    x + 1");
        let mut expected = String::from("running 1 test\ntest app::bad ... FAILED\n");
        for line in detail.lines() {
            let _ = writeln!(expected, "    {line}");
        }
        expected.push_str("\ntest result: FAILED. 0 passed; 1 failed; 0 filtered out\n");
        assert_eq!(outcome.stdout(), expected);
        assert!(!outcome.is_success());
        assert!(outcome.errors().is_empty());
    }

    #[test]
    fn other_runtime_failures_keep_the_original_display() {
        let mut report = TestReport::new(0);
        let error = RunError::FuelExhausted;
        let detail = error.to_string();
        report.record("app::fuel".into(), Some(error));
        let outcome = report.into_outcome();
        assert_eq!(
            outcome.stdout(),
            format!(
                "running 1 test\ntest app::fuel ... FAILED\n    {detail}\n\ntest result: FAILED. 0 passed; 1 failed; 0 filtered out\n"
            )
        );
        assert!(!outcome.is_success());
        assert!(outcome.errors().is_empty());
    }
}
