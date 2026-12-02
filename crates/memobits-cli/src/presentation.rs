use super::outcome::CommandOutcome;
use std::process::ExitCode;

/// Emit the final plain report after command execution. Immediate compiler
/// warnings and guest console output retain their existing execution points.
pub(super) fn emit(outcome: &CommandOutcome) -> ExitCode {
    emit_with(outcome, |text| print!("{text}"), |text| eprint!("{text}"))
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
