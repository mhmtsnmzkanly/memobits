use super::errors::CliResult;
use super::outcome::{CommandOutcome, CommandReport};
use std::process::ExitCode;

/// Emit the final plain report after command execution. Immediate compiler
/// warnings and guest console output retain their existing execution points.
pub(super) fn emit(result: CliResult<CommandReport>) -> ExitCode {
    let outcome = render(result);
    emit_with(&outcome, |text| print!("{text}"), |text| eprint!("{text}"))
}

/// Select the existing plain renderer only after dispatch has completed.
pub(super) fn render(result: CliResult<CommandReport>) -> CommandOutcome {
    CommandOutcome::from_result(result.map(|report| match report {
        CommandReport::Plain(outcome) => outcome,
        CommandReport::Test(report) => report.into_outcome(),
        CommandReport::Format(report) => report.into_outcome(),
    }))
}

fn emit_with(
    outcome: &CommandOutcome,
    mut stdout: impl FnMut(&str),
    mut stderr: impl FnMut(&str),
) -> ExitCode {
    stdout(outcome.stdout());
    for error in outcome.errors() {
        stderr(&error.to_string());
    }
    outcome.exit_code()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::errors::CliError;
    use std::cell::RefCell;

    #[test]
    fn structured_test_report_is_rendered_at_the_boundary() {
        let mut report = crate::test_report::TestReport::new(2);
        report.record("main::works".into(), None);
        let outcome = render(Ok(CommandReport::Test(report)));
        assert_eq!(
            outcome.stdout(),
            "running 1 test\ntest main::works ... ok\n\ntest result: ok. 1 passed; 0 failed; 2 filtered out\n"
        );
        assert!(outcome.is_success());
        assert!(outcome.errors().is_empty());
    }

    #[test]
    fn structured_formatter_report_preserves_failures_at_the_boundary() {
        use crate::format_report::{FileOutcome, FormatReport};
        let mut report = FormatReport::new(true);
        report.record(FileOutcome::Changed {
            name: "main.mb".into(),
            removed: 1,
            added: 2,
        });
        report.record(FileOutcome::Failed(CliError::usage("missing")));
        let outcome = render(Ok(CommandReport::Format(report)));
        assert_eq!(
            outcome.stdout(),
            "would reformat main.mb (-1 +2 lines)\nfmt: 1 file(s) would be reformatted, 0 already formatted\n"
        );
        assert_eq!(outcome.errors(), &[CliError::usage("missing")]);
        assert_eq!(outcome.exit_code(), ExitCode::FAILURE);
    }

    #[test]
    fn emits_report_before_ordered_errors() {
        let mut outcome = CommandOutcome::success("partial report\n".into());
        let first = CliError::usage("first");
        let second = CliError::usage("second");
        let expected = vec![
            ("stdout", "partial report\n".to_owned()),
            ("stderr", first.to_string()),
            ("stderr", second.to_string()),
        ];
        outcome.record_error(first);
        outcome.record_error(second);
        let events = RefCell::new(Vec::new());
        let code = emit_with(
            &outcome,
            |text| events.borrow_mut().push(("stdout", text.to_owned())),
            |text| events.borrow_mut().push(("stderr", text.to_owned())),
        );
        assert_eq!(events.into_inner(), expected);
        assert_eq!(code, ExitCode::FAILURE);
    }

    #[test]
    fn reports_without_errors_preserve_success_or_failure() {
        for (ok, expected) in [(true, ExitCode::SUCCESS), (false, ExitCode::FAILURE)] {
            let outcome = CommandOutcome::report("report\n".into(), ok);
            let mut output = String::new();
            let code = emit_with(
                &outcome,
                |text| output.push_str(text),
                |_| panic!("unexpected stderr"),
            );
            assert_eq!(output, "report\n");
            assert_eq!(code, expected);
        }
    }

    #[test]
    fn fatal_errors_preserve_empty_stdout_and_rendered_diagnostic() {
        let error = CliError::usage("invalid");
        let expected = error.to_string();
        let outcome = CommandOutcome::from_result(Err(error));
        let mut output = String::new();
        let mut errors = String::new();
        let code = emit_with(
            &outcome,
            |text| output.push_str(text),
            |text| errors.push_str(text),
        );
        assert!(output.is_empty());
        assert_eq!(errors, expected);
        assert_eq!(code, ExitCode::FAILURE);
    }
}
