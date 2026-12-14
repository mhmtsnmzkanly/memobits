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
    let stdout = String::from_utf8(output.stdout).unwrap();
    assert!(stdout.contains("\x1b["), "expected ANSI UI sequences");
    assert!(stdout.contains("Invalid selection."));
    assert!(stdout.contains("--- Mini Games Help ---"));
    assert!(stdout.contains("Battleship"));
    assert!(stdout.contains("Action (h = hit, s = stand, q = menu):"));
    assert!(stdout.contains("Column (0-6, or q = menu):"));
    assert!(stdout.contains("Move (w/a/s/d, q = menu):"));
    assert!(stdout.contains("Guess a letter (a-z, 0 = menu):"));
    assert!(stdout.contains("MASTERMIND"));
    assert!(stdout.contains("MINESWEEPER"));
    assert!(stdout.contains("ROGUELIKE"));
    assert!(stdout.contains("SNAKE"));
    assert!(stdout.contains("SOKOBAN"));
    assert!(stdout.contains("SUDOKU"));
    assert!(stdout.contains("TETRIS"));
    assert!(stdout.contains("WORDLE"));
    assert!(stdout.contains("Goodbye!"));
    assert!(stdout.ends_with("Result: i32(0)\n"));
}

#[test]
fn mini_games_consecutive_sessions_do_not_leak_state_in_wasm() {
    let manifest = manifest_path();
    let fixture = Fixture::new("mini-games-wasm");
    let wasm = fixture.0.join("mini-games.wasm");
    let wasm_arg = wasm.to_str().unwrap();

    let build = mb(&["build", "--project", &manifest, "--output", wasm_arg]);
    assert!(build.status.success(), "{build:?}");

    // Play Sokoban partway (`d`), quit to menu (`q`), launch Sokoban again and
    // solve it from the fresh initial state (`dssasdwwdwdss`), then solve Wordle
    // (`trace\ncrane`) and exit (`q`).
    let session = "10\nd\nq\n10\ndssasdwwdwdss\n13\ntrace\ncrane\nq\n";
    let output = run_with_stdin(&["run", wasm_arg, "--project", &manifest], session);
    assert!(output.status.success(), "{output:?}");
    assert!(output.stderr.is_empty());
    let stdout = String::from_utf8(output.stdout).unwrap();
    assert!(stdout.contains("Solved in "));
    assert!(stdout.contains(" moves."));
    assert!(stdout.contains("WIN in "));
    assert!(stdout.contains(" attempt(s)."));
    assert!(stdout.contains("Goodbye!"));
    assert!(stdout.ends_with("Result: i32(0)\n"));
}
