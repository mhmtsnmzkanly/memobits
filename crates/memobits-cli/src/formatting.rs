use super::args::{ensure_help_end, is_help, take_project};
use super::artifacts::{read_text, write_text};
use super::diagnostics::project_error;
use super::errors::{CliError, CliResult};
use super::help;
use memobits_diagnostics::{SourceFile, SourceId};
use memobits_project::Project;
use std::{
    ffi::OsString,
    fmt::Write,
    path::{Path, PathBuf},
};

/// What `mb fmt` produced: the stdout report, ordered errors and whether the
/// command succeeded (exit status 0).
pub(super) struct FmtOutcome {
    pub(super) stdout: String,
    pub(super) errors: Vec<CliError>,
    pub(super) ok: bool,
}

impl FmtOutcome {
    fn record_error(&mut self, error: CliError) {
        self.errors.push(error);
        self.ok = false;
    }
}

/// Lines removed and added once the unchanged head and tail are trimmed.
fn changed_lines(before: &str, after: &str) -> (usize, usize) {
    let old: Vec<&str> = before.lines().collect();
    let new: Vec<&str> = after.lines().collect();
    let head = old.iter().zip(&new).take_while(|(a, b)| a == b).count();
    let tail = old[head..]
        .iter()
        .rev()
        .zip(new[head..].iter().rev())
        .take_while(|(a, b)| a == b)
        .count();
    (old.len() - head - tail, new.len() - head - tail)
}

fn display_path(path: &Path) -> String {
    match std::env::current_dir() {
        Ok(current) => path
            .strip_prefix(&current)
            .unwrap_or(path)
            .display()
            .to_string(),
        Err(_) => path.display().to_string(),
    }
}

/// `mb fmt [--check] [--project PATH | FILE...]`.
pub(super) fn fmt_command(arguments: Vec<OsString>) -> CliResult<FmtOutcome> {
    let mut check = false;
    let mut selected = None;
    let mut files: Vec<PathBuf> = Vec::new();
    let mut args = arguments.into_iter();
    while let Some(arg) = args.next() {
        if is_help(&arg) {
            ensure_help_end(args.next().is_some())?;
            return Ok(FmtOutcome {
                stdout: help(),
                errors: Vec::new(),
                ok: true,
            });
        }
        if arg == "--check" {
            check = true;
        } else if arg == "--project" {
            take_project(&mut selected, &mut args)?;
        } else if arg.to_string_lossy().starts_with('-') {
            return Err(CliError::usage(format!(
                "unexpected fmt argument '{}'; fmt accepts --check, --project and source files",
                arg.to_string_lossy()
            )));
        } else {
            files.push(PathBuf::from(arg));
        }
    }
    if selected.is_some() && !files.is_empty() {
        return Err(CliError::usage(
            "fmt takes either --project or source files, not both",
        ));
    }
    if files.is_empty() {
        let project = Project::load(".", selected.as_deref()).map_err(project_error)?;
        files = project
            .modules
            .iter()
            .map(|module| module.path.clone())
            .collect();
    }
    let mut outcome = FmtOutcome {
        stdout: String::new(),
        errors: Vec::new(),
        ok: true,
    };
    let (mut changed, mut unchanged) = (0usize, 0usize);
    for (index, path) in files.iter().enumerate() {
        let name = display_path(path);
        let text = match read_text(path, &name) {
            Ok(text) => text,
            Err(error) => {
                outcome.record_error(error);
                continue;
            }
        };
        let id = SourceId(index as u32);
        match memobits_syntax::format::format_source(id, &text) {
            Ok(formatted) if formatted == text => unchanged += 1,
            Ok(formatted) => {
                changed += 1;
                let (removed, added) = changed_lines(&text, &formatted);
                if check {
                    let _ = writeln!(
                        outcome.stdout,
                        "would reformat {name} (-{removed} +{added} lines)"
                    );
                    outcome.ok = false;
                } else if let Err(error) = write_text(path, &name, &formatted) {
                    outcome.record_error(error);
                } else {
                    let _ = writeln!(
                        outcome.stdout,
                        "formatted {name} (-{removed} +{added} lines)"
                    );
                }
            }
            Err(memobits_syntax::format::FormatError::Syntax(diagnostics)) => {
                let source = SourceFile {
                    id,
                    name: &name,
                    text: &text,
                };
                outcome.record_error(CliError::source_diagnostics(diagnostics, |wanted| {
                    (wanted == id).then_some(source)
                }));
            }
            Err(memobits_syntax::format::FormatError::Internal(message)) => {
                outcome.record_error(CliError::Formatter { name, message });
            }
        }
    }
    let _ = if check {
        writeln!(
            outcome.stdout,
            "fmt: {changed} file(s) would be reformatted, {unchanged} already formatted"
        )
    } else {
        writeln!(
            outcome.stdout,
            "fmt: {changed} file(s) reformatted, {unchanged} unchanged"
        )
    };
    Ok(outcome)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn conflicting_fmt_inputs_are_usage_errors() {
        let arguments = ["--project", "project.toml", "source.mb"]
            .into_iter()
            .map(OsString::from)
            .collect();
        let error = fmt_command(arguments).err().expect("conflicting inputs");
        assert_eq!(
            error,
            CliError::usage("fmt takes either --project or source files, not both")
        );
    }

    #[test]
    fn fmt_keeps_errors_in_order_and_marks_failure() {
        let mut outcome = FmtOutcome {
            stdout: "report\n".to_owned(),
            errors: Vec::new(),
            ok: true,
        };
        outcome.record_error(CliError::usage("first"));
        outcome.record_error(CliError::usage("second"));
        assert_eq!(outcome.stdout, "report\n");
        assert!(!outcome.ok);
        assert_eq!(
            outcome.errors,
            vec![CliError::usage("first"), CliError::usage("second")]
        );
    }
}
