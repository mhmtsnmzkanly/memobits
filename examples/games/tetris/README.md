# Step-based Tetris

An interactive, step-based Tetris for the `[host] profile = "cli"` host. The
player moves one step per key: each key moves, rotates or drops the falling
piece by one step, and the board is redrawn after every step. There is no
gravity timer, so the program is deterministic.

The board is 10 columns by 20 rows, stored row-major in one fixed
`array<u8, 200>`. A piece is a 4 x 4 bit mask, and rotation is computed by
turning the mask, so each of the seven shapes needs only one base mask. The
pieces come in a fixed cycle (I, O, T, S, Z, J, L, I, ...).

- [src/tetris.mb](src/tetris.mb): the `TetrisGame` state, the mask and
  rotation helpers, collision checks, the piece moves, line clearing and the
  `test fn` items.
- [src/main.mb](src/main.mb): the terminal loop. It draws the framed board with
  `write_scalar`, reads one key per scalar from stdin, and returns the final
  score.

Keys: `a` moves left, `d` moves right, `r` rotates, `s` steps down (locking the
piece when it cannot go lower), and `q` quits. Any other key prints a short
hint. Line breaks are skipped, so `dds` piped on one line works like three
separate keys. Each full row is removed and scores 100 points. End of input
(EOF) stops the session cleanly. The game ends when a new piece does not fit.

Run from the repository root. Input is read from standard input, so pipe or
redirect a file of keys:

```sh
printf 'a\nd\nr\ns\nq\n' | cargo run -p memobits-cli -- run --project examples/games/tetris/project.toml
cargo run -p memobits-cli -- build --project examples/games/tetris/project.toml
cargo run -p memobits-cli -- run examples/games/tetris/target/memobits/app.wasm --project examples/games/tetris/project.toml < keys.txt
```

Because the program is interactive, the standalone Wasm artifact also needs the
project manifest for its CLI host imports (as `text-io` and `hangman` do).

## Tests

`test fn` items in `src/tetris.mb` cover clearing a full row with the row above
falling into its place, the left and right walls stopping a piece, and the
rotation mask of the I piece.

```sh
cargo run -p memobits-cli -- test --project examples/games/tetris/project.toml
```

The report ends with:

```text
test result: ok. 3 passed; 0 failed; 0 filtered out
```

## Expected output

With no input (standard input at EOF), the game draws the first piece, prompts
once, and stops cleanly:

```text
Tetris: a/d move, r rotate, s step down, q quit.
|..........|
|...####...|
|..........|
|..........|
|..........|
|..........|
|..........|
|..........|
|..........|
|..........|
|..........|
|..........|
|..........|
|..........|
|..........|
|..........|
|..........|
|..........|
|..........|
|..........|
Score: 0
Action (a/d/s/r/q): 
Input ended before the game finished.
Final score: 0
Result: i32(0)
```
