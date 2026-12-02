use std::process::{Command, Output};

/// Run the CLI without changing the test process's working directory.
pub(crate) fn mb(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_mb"))
        .args(args)
        .output()
        .unwrap()
}
