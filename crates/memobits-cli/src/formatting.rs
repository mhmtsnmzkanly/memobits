use super::diagnostics::{diagnostic, project_error};
use super::help;
use memobits_diagnostics::{render_with, SourceFile, SourceId};
use memobits_project::Project;
use std::{
    ffi::OsString,
    fmt::Write,
    fs,
    path::{Path, PathBuf},
};

/// What `mb fmt` produced: the stdout report, the stderr text and whether the
/// command succeeded (exit status 0).
pub(super) struct FmtOutcome {
    pub(super) stdout: String,
    pub(super) stderr: String,
    pub(super) ok: bool,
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
pub(super) fn fmt_command(arguments: Vec<OsString>) -> Result<FmtOutcome, String> {
    let mut check = false;
    let mut selected = None;
    let mut files: Vec<PathBuf> = Vec::new();
    let mut args = arguments.into_iter();
    while let Some(arg) = args.next() {
        if arg == "--help" || arg == "-h" {
            if args.next().is_some() {
                return Err(diagnostic(4, "unexpected arguments after --help"));
            }
            return Ok(FmtOutcome {
                stdout: help(),
                stderr: String::new(),
                ok: true,
            });
        }
        if arg == "--check" {
            check = true;
        } else if arg == "--project" {
            if selected.is_some() {
                return Err(diagnostic(4, "--project may only be specified once"));
            }
            selected = Some(
                args.next()
                    .filter(|value| !value.is_empty() && !value.to_string_lossy().starts_with('-'))
                    .map(PathBuf::from)
                    .ok_or_else(|| diagnostic(4, "--project requires a manifest path"))?,
            );
        } else if arg.to_string_lossy().starts_with('-') {
            return Err(diagnostic(
                4,
                format!(
                    "unexpected fmt argument '{}'; fmt accepts --check, --project and source files",
                    arg.to_string_lossy()
                ),
            ));
        } else {
            files.push(PathBuf::from(arg));
        }
    }
    if selected.is_some() && !files.is_empty() {
        return Err(diagnostic(
            4,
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
        stderr: String::new(),
        ok: true,
    };
    let (mut changed, mut unchanged) = (0usize, 0usize);
    for (index, path) in files.iter().enumerate() {
        let name = display_path(path);
        let text = match fs::read_to_string(path) {
            Ok(text) => text,
            Err(error) => {
                outcome
                    .stderr
                    .push_str(&diagnostic(1, format!("{name}: {error}")));
                outcome.ok = false;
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
                } else if let Err(error) = fs::write(path, &formatted) {
                    outcome
                        .stderr
                        .push_str(&diagnostic(1, format!("{name}: {error}")));
                    outcome.ok = false;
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
                for diagnostic in &diagnostics {
                    outcome.stderr.push_str(&render_with(diagnostic, &|wanted| {
                        (wanted == id).then_some(source)
                    }));
                }
                outcome.ok = false;
            }
            Err(memobits_syntax::format::FormatError::Internal(message)) => {
                outcome.stderr.push_str(&diagnostic(
                    8,
                    format!("{name}: the formatter could not format this file safely ({message}); it was left unchanged"),
                ));
                outcome.ok = false;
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
