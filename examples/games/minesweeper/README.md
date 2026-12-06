# Interactive minesweeper

An 8 by 8 minesweeper game played over standard input and output. The mine
layout is fixed (10 mines), so every run is deterministic. Each line of input is
one command:

- `r x y` reveals cell `(x, y)`; a zero-count cell opens its neighbors recursively.
- `f x y` toggles a flag on an unrevealed cell.

The board is printed after every applied command. Cells are shown as `#`
(hidden), `F` (flagged), `*` (revealed mine), `.` (revealed zero), or a digit
(revealed neighbor count). Invalid lines and out-of-range coordinates are
ignored. Revealing a mine ends the session. Clearing every safe cell also ends
it. EOF ends the session as well. `main` returns the number of applied commands.

The `memobits:console` imports (`read_scalar`, `write_scalar`) come from
`[host] profile = "cli"` in [project.toml](project.toml), so run the project
with its manifest. The program reads stdin with `read_scalar`, which returns
`0x110000` at EOF; the interactive loop handles CRLF and EOF without trapping.

- [src/board.mb](src/board.mb): `CellState`, `GameGrid`, neighbor counting,
  recursive flood fill, flags, and the win check.
- [src/main.mb](src/main.mb): the line parser, board rendering, and the loop.

Run from the repository root:

```sh
cargo run -p memobits-cli -- run --project examples/games/minesweeper/project.toml < /dev/null
printf 'r 7 0\nf 1 0\n' | cargo run -p memobits-cli -- run --project examples/games/minesweeper/project.toml
cargo run -p memobits-cli -- build --project examples/games/minesweeper/project.toml
cargo run -p memobits-cli -- run examples/games/minesweeper/target/memobits/app.wasm --project examples/games/minesweeper/project.toml < /dev/null
cargo run -p memobits-cli -- exec examples/games/minesweeper/target/memobits/app.wasm --project examples/games/minesweeper/project.toml < /dev/null
```

The `--project` flag is required on the Wasm runs, because the `memobits:console`
imports are resolved from the manifest. Without it, the artifact is rejected with
`unsupported WebAssembly import 'memobits:console.read_scalar'`.

Current limits: `const`
arrays are rejected (the mine coordinates are built in `new_game`), and the
mine layout is fixed rather than random.

## Tests

`test fn` items in [src/board.mb](src/board.mb) check neighbor counts, the
zero-cell flood fill, the mine-hit loss, and flags that stop the flood fill.

```sh
cargo run -p memobits-cli -- test --project examples/games/minesweeper/project.toml
```

The report ends with:

```text
test result: ok. 4 passed; 0 failed; 0 filtered out
```

## Expected output

With empty input (the documented run uses `< /dev/null`), the program prints
the hidden board and exits with `Result: i32(0)`. Source and standalone Wasm
runs print exactly the following on stdout, with empty stderr:

```text
# # # # # # # # 
# # # # # # # # 
# # # # # # # # 
# # # # # # # # 
# # # # # # # # 
# # # # # # # # 
# # # # # # # # 
# # # # # # # # 
Result: i32(0)
```
