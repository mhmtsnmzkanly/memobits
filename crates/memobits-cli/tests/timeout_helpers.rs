#[path = "common/timeout.rs"]
mod timeout_support;

use std::{
    io::{self, Write},
    process::Command,
    thread,
    time::Duration,
};
use timeout_support::run_with_timeout;

const CHILD_MODE: &str = "MEMOBITS_TIMEOUT_TEST_CHILD";
const OUTPUT_BYTES: usize = 256 * 1024;

fn child_command(mode: &str) -> Command {
    let mut command = Command::new(std::env::current_exe().unwrap());
    command
        .args(["--exact", "timeout_child", "--nocapture"])
        .env(CHILD_MODE, mode);
    command
}

// Only the subprocess emits output or sleeps; the normal harness run is a no-op.
#[test]
fn timeout_child() {
    match std::env::var(CHILD_MODE).as_deref() {
        Ok("output") => {
            io::stdout()
                .lock()
                .write_all(&vec![b'x'; OUTPUT_BYTES])
                .unwrap();
            io::stderr()
                .lock()
                .write_all(&vec![b'y'; OUTPUT_BYTES])
                .unwrap();
        }
        Ok("sleep") => thread::sleep(Duration::from_secs(30)),
        _ => {}
    }
}

#[test]
fn drains_large_stdout_and_stderr_without_blocking() {
    let output = run_with_timeout(
        &mut child_command("output"),
        Duration::from_secs(10),
        Duration::from_millis(20),
        "large output child timed out",
    );
    assert!(output.status.success());
    let stdout_count = output.stdout.iter().filter(|&&byte| byte == b'x').count();
    let stderr_count = output.stderr.iter().filter(|&&byte| byte == b'y').count();
    assert!(stdout_count >= OUTPUT_BYTES);
    assert!(stderr_count >= OUTPUT_BYTES);
}

#[test]
#[should_panic(expected = "sleeping child timed out")]
fn terminates_a_child_that_exceeds_the_deadline() {
    run_with_timeout(
        &mut child_command("sleep"),
        Duration::from_secs(1),
        Duration::from_millis(20),
        "sleeping child timed out",
    );
}
