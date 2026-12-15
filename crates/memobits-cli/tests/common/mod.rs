use std::{
    fs,
    io::Write,
    path::{Path, PathBuf},
    process::{Command, Output, Stdio},
    sync::atomic::{AtomicU64, Ordering},
};

static NEXT: AtomicU64 = AtomicU64::new(0);

/// A unique test directory, removed even when a test panics.
pub(crate) struct Fixture(pub(crate) PathBuf);

impl Fixture {
    #[allow(dead_code)]
    pub(crate) fn app_path(&self) -> String {
        let text = fs::read_to_string(self.0.join("project.toml")).unwrap();
        let manifest = memobits_project::Manifest::parse(&text).unwrap();
        format!("target/cli/{}.wasm", manifest.package.name)
    }

    pub(crate) fn new(prefix: &str) -> Self {
        let path = std::env::temp_dir().join(format!(
            "{prefix}-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir(&path).unwrap();
        Self(path)
    }

    pub(crate) fn write(&self, name: impl AsRef<Path>, bytes: impl AsRef<[u8]>) {
        let path = self.0.join(name);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, bytes).unwrap();
    }

    pub(crate) fn run(&self, args: &[&str]) -> Output {
        Command::new(env!("CARGO_BIN_EXE_mb"))
            .current_dir(&self.0)
            .args(args)
            .output()
            .unwrap()
    }

    #[allow(dead_code)]
    pub(crate) fn run_with_stdin(&self, args: &[&str], input: &[u8]) -> Output {
        let mut child = Command::new(env!("CARGO_BIN_EXE_mb"))
            .current_dir(&self.0)
            .args(args)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        child.stdin.take().unwrap().write_all(input).unwrap();
        child.wait_with_output().unwrap()
    }
}

impl Drop for Fixture {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// Tests deliberately change memory limits or replace an instruction.
/// Publish a matching locator so the runner can still verify the artifact.
#[allow(dead_code)]
pub fn write_rewritten_wasm(path: &Path, bytes: Vec<u8>) {
    let header = memobits_package_abi::artifact::Header::read(&bytes)
        .unwrap()
        .unwrap();
    let filename = path.file_name().unwrap().to_str().unwrap();
    let json = header.locator_json(filename, &bytes).unwrap();
    fs::write(path, bytes).unwrap();
    fs::write(path.with_extension("json"), json).unwrap();
}
