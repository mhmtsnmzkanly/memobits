use super::errors::{CliError, CliResult};
use memobits_project::Project;
use std::{
    fmt::Display,
    fs::{self, OpenOptions},
    io::Write,
    path::{Path, PathBuf},
    sync::atomic::{AtomicU64, Ordering},
};

static NEXT_TEMP: AtomicU64 = AtomicU64::new(0);

fn default_output(project: &Project, filename: &str) -> PathBuf {
    project
        .manifest_path
        .parent()
        .unwrap_or(Path::new("."))
        .join("target")
        .join("memobits")
        .join(filename)
}

pub(super) fn default_build_output(project: &Project, library: bool, component: bool) -> PathBuf {
    let filename = match (library, component) {
        (false, false) => "app.wasm",
        (true, false) => "library.wasm",
        (false, true) => "component.wasm",
        (true, true) => "library-component.wasm",
    };
    default_output(project, filename)
}

pub(super) fn default_test_output(project: &Project) -> PathBuf {
    default_output(project, "tests.wasm")
}

pub(super) fn read_bytes(path: impl AsRef<Path>) -> CliResult<Vec<u8>> {
    let path = path.as_ref();
    fs::read(path).map_err(|error| CliError::file(path.display(), error))
}

// The caller supplies the displayed name: fmt intentionally uses a different
// presentation of paths than the standalone source commands.
pub(super) fn read_text(path: &Path, name: impl Display) -> CliResult<String> {
    fs::read_to_string(path).map_err(|error| CliError::file(name, error))
}

pub(super) fn write_text(path: &Path, name: impl Display, text: &str) -> CliResult<()> {
    fs::write(path, text).map_err(|error| CliError::file(name, error))
}

pub(super) fn write_atomically(path: &Path, bytes: &[u8]) -> CliResult<()> {
    let parent = path
        .parent()
        .filter(|parent| !parent.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    fs::create_dir_all(parent).map_err(|error| CliError::file(parent.display(), error))?;
    let mut temp_path = None;
    let mut temp_file = None;
    for _ in 0..16 {
        let sequence = NEXT_TEMP.fetch_add(1, Ordering::Relaxed);
        let candidate = parent.join(format!(
            ".memobits-build-{}-{sequence}.tmp",
            std::process::id()
        ));
        match OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&candidate)
        {
            Ok(file) => {
                temp_path = Some(candidate);
                temp_file = Some(file);
                break;
            }
            Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(error) => return Err(CliError::file(candidate.display(), error)),
        }
    }
    let Some(temp_path) = temp_path else {
        return Err(CliError::TemporaryOutput);
    };
    let mut temp_file = temp_file.expect("temporary file path and handle are paired");
    if let Err(error) = temp_file
        .write_all(bytes)
        .and_then(|()| temp_file.sync_all())
    {
        let _ = fs::remove_file(&temp_path);
        return Err(CliError::file(temp_path.display(), error));
    }
    drop(temp_file);
    if let Err(error) = fs::rename(&temp_path, path) {
        let _ = fs::remove_file(&temp_path);
        return Err(CliError::file(path.display(), error));
    }
    Ok(())
}
