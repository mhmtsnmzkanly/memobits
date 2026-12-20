//! End-to-end integration tests for `examples/apps/mini-games`.
#[path = "common/command.rs"]
mod command_support;
#[allow(dead_code)]
mod common;

use command_support::mb;
use common::Fixture;
use std::{
    io::Write,
    path::Path,
    process::{Command, Output, Stdio},
};

fn run_with_stdin(args: &[&str], stdin_data: &str) -> Output {
    let mut child = Command::new(env!("CARGO_BIN_EXE_mb"))
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .as_mut()
        .unwrap()
        .write_all(stdin_data.as_bytes())
        .unwrap();
    child.wait_with_output().unwrap()
}

fn manifest_path() -> String {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../examples/apps/mini-games/project.toml")
        .to_str()
        .unwrap()
        .to_string()
}

fn strip_ansi(input: &str) -> String {
    let mut out = String::with_capacity(input.len());
    let mut chars = input.chars().peekable();
    while let Some(ch) = chars.next() {
        if ch == '\x1b' && chars.peek() == Some(&'[') {
            chars.next();
            for c in chars.by_ref() {
                if c.is_ascii_alphabetic() {
                    break;
                }
            }
        } else {
            out.push(ch);
        }
    }
    out
}

#[test]
fn mini_games_launches_every_game_returns_to_menu_and_exits_cleanly() {
    let manifest = manifest_path();
    let session = "\
99
h

1
q
2
q
3
q
4
q
5
0
6
q
7
q
8
q
9
q
10
q
11
q
12
q
13
q
q
";
    let output = run_with_stdin(
        &["run", "--project", &manifest, "--allow", "console"],
        session,
    );
    assert!(output.status.success(), "{output:?}");
    assert!(
        output.stderr.is_empty(),
        "unexpected stderr: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    let raw = String::from_utf8(output.stdout).unwrap();
    // Default startup is Plain mode: entire session has zero ESC characters.
    assert!(
        !raw.contains('\x1b'),
        "expected zero ESC bytes in default plain session"
    );
    assert!(raw.contains(
        "Invalid selection. Enter 1-13, h for help, a for ANSI, p for Plain, or q to exit."
    ));
    assert!(raw.contains("--- Mini Games Help ---"));
    assert!(raw.contains("=== BATTLESHIP ==="));
    assert!(raw.contains("=== BLACKJACK ==="));
    assert!(raw.contains("=== CONNECT-4 ==="));
    assert!(raw.contains("=== 2048 ==="));
    assert!(raw.contains("=== HANGMAN ==="));
    assert!(raw.contains("=== MASTERMIND ==="));
    assert!(raw.contains("=== MINESWEEPER (8x8) ==="));
    assert!(raw.contains("=== ROGUELIKE ==="));
    assert!(raw.contains("=== SNAKE ==="));
    assert!(raw.contains("=== SOKOBAN ==="));
    assert!(raw.contains("=== SUDOKU (9x9) ==="));
    assert!(raw.contains("=== TETRIS ==="));
    assert!(raw.contains("=== WORDLE ==="));
    assert!(raw.ends_with("Goodbye!\nResult: i32(0)\n"));
}

#[test]
fn mini_games_deterministic_completions_and_state_isolation_in_wasm() {
    let manifest = manifest_path();
    let fixture = Fixture::new("mini-games-wasm");
    let wasm = fixture.0.join("mini-games.wasm");
    let wasm_arg = wasm.to_str().unwrap();

    let build = mb(&[
        "build",
        "--core",
        "--project",
        &manifest,
        "--output",
        wasm_arg,
    ]);
    assert!(build.status.success(), "{build:?}");

    // 1. Enable ANSI mode (`a`), play Sokoban partway (`d`), quit (`q`),
    //    then relaunch Sokoban and solve it from a clean initial state (`dssasdwwdwdss`).
    // 2. Return to menu, launch Mastermind (`6`) and solve (`2416`).
    // 3. Return to menu, launch Wordle (`13`) and solve (`trace\ncrane`).
    // 4. Exit cleanly (`q`).
    let session = "a\n10\nd\nq\n10\ndssasdwwdwdss\n6\n2416\n13\ntrace\ncrane\nq\n";
    let output = run_with_stdin(&["run", wasm_arg, "--allow", "console"], session);
    assert!(output.status.success(), "{output:?}");
    assert!(output.stderr.is_empty());
    let raw = String::from_utf8(output.stdout).unwrap();
    assert!(raw.contains("\x1b["), "expected ANSI sequences after `a`");
    let plain = strip_ansi(&raw);

    assert!(plain.contains("Solved in 13 moves."), "{plain}");
    assert!(plain.contains("B:4") && plain.contains("C:0"), "{plain}");
    assert!(plain.contains("Solved!"), "{plain}");
    assert!(plain.contains("WIN in 2 attempt(s)."), "{plain}");
    assert!(plain.ends_with("Goodbye!\nResult: i32(0)\n"));
}

#[test]
fn mini_games_default_plain_startup_and_ansi_round_trip() {
    let manifest = manifest_path();

    // 1. Default startup + game + quit (`6\n2416\nq\n`): zero ESC bytes in entire stdout.
    let plain_session = run_with_stdin(
        &["run", "--project", &manifest, "--allow", "console"],
        "6\n2416\nq\n",
    );
    assert!(plain_session.status.success(), "{plain_session:?}");
    assert!(plain_session.stderr.is_empty());
    let plain_stdout = String::from_utf8(plain_session.stdout).unwrap();
    assert!(
        !plain_stdout.contains('\x1b'),
        "default startup emitted ESC:\n{plain_stdout}"
    );
    assert!(plain_stdout.contains("Solved!"));
    assert!(plain_stdout.ends_with("Goodbye!\nResult: i32(0)\n"));

    // 2. Startup (Plain, 0 ESC) -> `a` (ANSI) -> launch & quit game (`6\nq\n`) ->
    //    `p` (Plain) -> launch & solve game (`6\n2416\n`) -> quit (`q\n`).
    let roundtrip = run_with_stdin(
        &["run", "--project", &manifest, "--allow", "console"],
        "a\n6\nq\np\n6\n2416\nq\n",
    );
    assert!(roundtrip.status.success(), "{roundtrip:?}");
    assert!(roundtrip.stderr.is_empty());
    let raw = String::from_utf8(roundtrip.stdout).unwrap();

    // Before `a` is processed (everything up to and including the first prompt),
    // zero ESC bytes were emitted.
    let first_prompt_end = raw.find("q = exit): ").unwrap() + "q = exit): ".len();
    assert!(
        !raw[..first_prompt_end].contains('\x1b'),
        "ESC emitted during default plain startup:\n{}",
        &raw[..first_prompt_end]
    );

    let ansi_marker = "ANSI color mode enabled.";
    let ansi_idx = raw.find(ansi_marker).expect("ANSI confirmation missing");

    let plain_marker = "Plain text mode enabled.";
    let plain_idx = raw.find(plain_marker).expect("Plain confirmation missing");
    // Between `a` and `p`, ANSI mode emitted ESC sequences.
    assert!(
        raw[ansi_idx..plain_idx].contains("\x1b["),
        "expected ANSI escapes between `a` and `p`"
    );
    // After `p`, Plain mode emits zero ESC bytes for the remainder of the session.
    let after_plain = &raw[plain_idx..];
    assert!(
        !after_plain.contains('\x1b'),
        "ESC emitted after returning to Plain mode:\n{after_plain}"
    );
    assert!(after_plain.contains("Solved!"));
    assert!(after_plain.ends_with("Goodbye!\nResult: i32(0)\n"));

    // 3. Empty stdin (EOF) produces zero ESC bytes and exits cleanly.
    let eof_out = run_with_stdin(&["run", "--project", &manifest, "--allow", "console"], "");
    assert!(eof_out.status.success(), "{eof_out:?}");
    assert!(eof_out.stderr.is_empty());
    let eof_raw = String::from_utf8(eof_out.stdout).unwrap();
    assert!(!eof_raw.contains('\x1b'), "EOF startup emitted ESC");
    assert!(eof_raw.ends_with("Goodbye!\nResult: i32(0)\n"));
}
