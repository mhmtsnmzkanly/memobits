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
    let output = run_with_stdin(&["run", "--project", &manifest], session);
    assert!(output.status.success(), "{output:?}");
    assert!(
        output.stderr.is_empty(),
        "unexpected stderr: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    let raw = String::from_utf8(output.stdout).unwrap();
    assert!(raw.contains("\x1b["), "expected ANSI UI sequences");
    let plain = strip_ansi(&raw);
    assert!(plain.contains("Invalid selection. Enter 1-13, h for help, p for mode, or q to exit."));
    assert!(plain.contains("--- Mini Games Help ---"));
    assert!(plain.contains("=== BATTLESHIP ==="));
    assert!(plain.contains("=== BLACKJACK ==="));
    assert!(plain.contains("=== CONNECT-4 ==="));
    assert!(plain.contains("=== 2048 ==="));
    assert!(plain.contains("=== HANGMAN ==="));
    assert!(plain.contains("=== MASTERMIND ==="));
    assert!(plain.contains("=== MINESWEEPER (8x8) ==="));
    assert!(plain.contains("=== ROGUELIKE ==="));
    assert!(plain.contains("=== SNAKE ==="));
    assert!(plain.contains("=== SOKOBAN ==="));
    assert!(plain.contains("=== SUDOKU (9x9) ==="));
    assert!(plain.contains("=== TETRIS ==="));
    assert!(plain.contains("=== WORDLE ==="));
    assert!(plain.ends_with("Goodbye!\nResult: i32(0)\n"));
}

#[test]
fn mini_games_deterministic_completions_and_state_isolation_in_wasm() {
    let manifest = manifest_path();
    let fixture = Fixture::new("mini-games-wasm");
    let wasm = fixture.0.join("mini-games.wasm");
    let wasm_arg = wasm.to_str().unwrap();

    let build = mb(&["build", "--project", &manifest, "--output", wasm_arg]);
    assert!(build.status.success(), "{build:?}");

    // 1. Play Sokoban partway (`d`), quit (`q`), then relaunch Sokoban and solve
    //    it from a clean initial state (`dssasdwwdwdss`).
    // 2. Return to menu, launch Mastermind (`6`) and solve (`2416`).
    // 3. Return to menu, launch Wordle (`13`) and solve (`trace\ncrane`).
    // 4. Exit cleanly (`q`).
    let session = "10\nd\nq\n10\ndssasdwwdwdss\n6\n2416\n13\ntrace\ncrane\nq\n";
    let output = run_with_stdin(&["run", wasm_arg, "--project", &manifest], session);
    assert!(output.status.success(), "{output:?}");
    assert!(output.stderr.is_empty());
    let plain = strip_ansi(&String::from_utf8(output.stdout).unwrap());

    assert!(plain.contains("Solved in 13 moves."), "{plain}");
    assert!(plain.contains("B:4") && plain.contains("C:0"), "{plain}");
    assert!(plain.contains("Solved!"), "{plain}");
    assert!(plain.contains("WIN in 2 attempt(s)."), "{plain}");
    assert!(plain.ends_with("Goodbye!\nResult: i32(0)\n"));
}

#[test]
fn mini_games_plain_mode_and_eof_handling() {
    let manifest = manifest_path();

    // Explicit Plain mode (`p`) emits zero ANSI escape sequences afterwards.
    let output = run_with_stdin(&["run", "--project", &manifest], "p\n6\n2416\nq\n");
    assert!(output.status.success(), "{output:?}");
    assert!(output.stderr.is_empty());
    let raw = String::from_utf8(output.stdout).unwrap();
    let marker = "Switched to Plain text mode.";
    let idx = raw.find(marker).expect("plain mode confirmation missing");
    let after_switch = &raw[idx..];
    assert!(
        !after_switch.contains('\x1b'),
        "unexpected ANSI escape in plain mode:\n{after_switch}"
    );
    assert!(after_switch.contains("Solved!"));
    assert!(after_switch.ends_with("Goodbye!\nResult: i32(0)\n"));

    // Empty stdin triggers clean EOF exit.
    let eof_out = run_with_stdin(&["run", "--project", &manifest], "");
    assert!(eof_out.status.success(), "{eof_out:?}");
    assert!(eof_out.stderr.is_empty());
    let eof_plain = strip_ansi(&String::from_utf8(eof_out.stdout).unwrap());
    assert!(eof_plain.ends_with("Goodbye!\nResult: i32(0)\n"));
}
