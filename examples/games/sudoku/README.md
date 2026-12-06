# Interactive Sudoku

An interactive 9x9 Sudoku for the `[host] profile = "cli"` host. The puzzle is
a fixed grid, so the game is deterministic. Cells filled by the puzzle are
locked. The game draws the board after every command, and the board is checked
when every cell is filled.

- [src/sudoku.mb](src/sudoku.mb): the `SudokuBoard` state (`array<u8, 81>` cells
  and `array<bool, 81>` locked flags, row-major) with pure rules: `new_board`,
  `board_from_text`, `conflicts` (row, column and 3x3 box peers), `set_cell`,
  `validate_board`, `is_full`, `find_hint`, and the `test fn` checks.
- [src/main.mb](src/main.mb): the terminal loop. It reads one line per command
  with `read_scalar`, draws the board with `write_scalar`, and returns `1` when
  a full board is valid or `0` when the input ends or the player quits.

Commands, one per line, with 0-based row and column:

- `row col value`, for example `0 2 4`. A value of `0` clears an unlocked cell.
  Locked cells, out-of-range coordinates and digits that conflict in the row,
  column or box are rejected without changing the board.
- `h` prints a hint: the first empty cell that has exactly one legal digit.
- `q` quits.

Behavior notes:

- Only single-digit values are accepted. Digits after the third one on a line
  are ignored.
- End of input (EOF) ends the game cleanly with `Result: i32(0)`.

Run from the repository root. Input is read from standard input, so pipe a
file of commands, one per line:

```sh
printf '0 2 4\nh\nq\n' | cargo run -p memobits-cli -- run --project examples/games/sudoku/project.toml
cargo run -p memobits-cli -- build --project examples/games/sudoku/project.toml
cargo run -p memobits-cli -- run examples/games/sudoku/target/memobits/app.wasm --project examples/games/sudoku/project.toml < commands.txt
```

Because the program is interactive, the standalone Wasm artifact also needs the
project manifest for its CLI host imports (as `text-io` does).

## Tests

`test fn` items in `src/sudoku.mb` cover row, column and box conflicts (with
one legal move placed), `validate_board` on a solved board and on a board with
a repeated digit, locked cells that cannot be overwritten or cleared, and the
single-candidate hint.

```sh
cargo run -p memobits-cli -- test --project examples/games/sudoku/project.toml
```

The report ends with:

```text
test result: ok. 4 passed; 0 failed; 0 filtered out
```

## Expected output

With no input (standard input at EOF), the game draws the puzzle, prompts
once, and stops cleanly:

```text
Sudoku: enter `row col value` (0-8, 0-8, 0-9; 0 clears).
Type h for a hint or q to quit.
5 3 . | . 7 . | . . .
6 . . | 1 9 5 | . . .
. 9 8 | . . . | . 6 .
------+-------+------
8 . . | . 6 . | . . 3
4 . . | 8 . 3 | . . 1
7 . . | . 2 . | . . 6
------+-------+------
. 6 . | . . . | 2 8 .
. . . | 4 1 9 | . . 5
. . . | . 8 . | . 7 9
Enter row, col, value: 
Input ended.
Result: i32(0)
```
