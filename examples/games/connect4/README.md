# Connect-4 against a minimax computer

An interactive Connect-4 game for the `[host] profile = "cli"` host. You play
`X` and move first; the computer plays `O` with a depth-4 minimax search (no
alpha-beta pruning). Enter a column from `0` to `6` on each line; the first
non-blank character is the column and the rest of the line is ignored.

- [src/board.mb](src/board.mb): the `Cell` enum, the `Board` struct with a
  fixed `array<Cell, 42>`, in-place `drop_piece` and `undo_drop` (the search
  never copies the board), `has_four` for horizontal, vertical and diagonal
  wins, and the `test fn` checks for winning detection and drop/undo.
- [src/minimax.mb](src/minimax.mb): `minimax(share Board, depth, maximizing)`,
  which scores wins by remaining depth, and `find_best_move(share Board)`,
  which tries columns centre-first. The `test fn` checks that the computer
  blocks a horizontal three.
- [src/main.mb](src/main.mb): the terminal loop. It draws the board with
  `read_scalar` and `write_scalar`, applies the human and computer moves, and
  returns `1` when the human wins, `2` when the computer wins, and `0` for a
  draw or when input ends (EOF).

Players are `u32` codes (`HUMAN = 1`, `COMPUTER = 2`, `EMPTY = 0`) rather than
`Cell` values, because enum values are move-only in Memobits and cannot be
passed by value into recursive calls.

Run from the repository root. Input is read from standard input, so pipe a file
of columns, one per line. This script plays a short game that the computer
wins with a vertical column in column `3`:

```sh
printf '0\n0\n0\n1\n2\n4\n5\n' | cargo run -p memobits-cli -- run --project examples/games/connect4/project.toml
cargo run -p memobits-cli -- build --project examples/games/connect4/project.toml
cargo run -p memobits-cli -- run examples/games/connect4/target/memobits/app.wasm --project examples/games/connect4/project.toml
```

Because the program is interactive, the standalone Wasm artifact also needs the
project manifest for its CLI host imports (as `hangman` and `text-io` do).

## Tests

`test fn` items in `src/board.mb` and `src/minimax.mb` cover horizontal and
vertical wins, drop and undo, and the computer blocking a horizontal three.

```sh
cargo run -p memobits-cli -- test --project examples/games/connect4/project.toml
```

The report ends with:

```text
test result: ok. 3 passed; 0 failed; 0 filtered out
```

## Expected output

With no input (standard input at EOF), the game draws the empty board, prompts
once, and stops cleanly:

```text
. . . . . . .
. . . . . . .
. . . . . . .
. . . . . . .
. . . . . . .
. . . . . . .
0 1 2 3 4 5 6
Column (0-6): 
Input ended before the game finished.
Result: i32(0)
```
