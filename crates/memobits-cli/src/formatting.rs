use super::args::{ensure_help_end, is_help, take_project};
use super::artifacts::{read_text, write_text};
use super::diagnostics::project_error;
use super::errors::{CliError, CliResult};
use super::format_report::{FileOutcome, FormatReport};
use super::help;
use super::outcome::{CommandOutcome, CommandReport};
use memobits_diagnostics::{SourceFile, SourceId};

use std::{
    ffi::OsString,
    path::{Path, PathBuf},
};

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
pub(super) fn fmt_command(arguments: Vec<OsString>) -> CliResult<CommandReport> {
    let mut check = false;
    let mut selected = None;
    let mut files: Vec<PathBuf> = Vec::new();
    let mut args = arguments.into_iter();
    while let Some(arg) = args.next() {
        if is_help(&arg) {
            ensure_help_end(args.next().is_some())?;
            return Ok(CommandReport::Plain(CommandOutcome::success(help())));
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
        let project =
            crate::web_project::load(".", selected.as_deref(), None).map_err(project_error)?;
        files = project
            .modules
            .iter()
            .filter(|module| module.path.starts_with(&project.source_root))
            .map(|module| module.path.clone())
            .collect();
    }
    let mut report = FormatReport::new(check);
    for (index, path) in files.iter().enumerate() {
        let name = display_path(path);
        let text = match read_text(path, &name) {
            Ok(text) => text,
            Err(error) => {
                report.record(FileOutcome::Failed(error));
                continue;
            }
        };
        let id = SourceId(index as u32);
        let result = match memobits_syntax::format::format_source(id, &text) {
            Ok(formatted) if formatted == text => FileOutcome::Unchanged,
            Ok(formatted) => {
                let (removed, added) = changed_lines(&text, &formatted);
                let write = if check {
                    Ok(())
                } else {
                    write_text(path, &name, &formatted)
                };
                if let Err(error) = write {
                    report.record(FileOutcome::WriteFailed(error));
                    continue;
                }
                FileOutcome::Changed {
                    name,
                    removed,
                    added,
                }
            }
            Err(memobits_syntax::format::FormatError::Syntax(diagnostics)) => {
                let source = SourceFile {
                    id,
                    name: &name,
                    text: &text,
                };
                FileOutcome::Failed(CliError::source_diagnostics(diagnostics, |wanted| {
                    (wanted == id).then_some(source)
                }))
            }
            Err(memobits_syntax::format::FormatError::Internal(message)) => {
                FileOutcome::Failed(CliError::Formatter { name, message })
            }
        };
        report.record(result);
    }
    Ok(CommandReport::Format(report))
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
}
