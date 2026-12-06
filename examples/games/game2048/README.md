# Interactive 2048

This example plays 2048 on a 4x4 board over standard input and output. The
board is a fixed `array<u32, 16>` inside a `Grid2048` struct that also holds
the score and a Xorshift32 seed, so tile spawning is deterministic.

- [src/logic.mb](src/logic.mb): `Grid2048`, `slide_left` (the only hand-written
  slide), `rotate_cw` and `rotate_times` so that `w`, `s` and `d` reuse
  `slide_left`, `apply_move`, `spawn_random_tile`, and the `test fn` checks.
- [src/main.mb](src/main.mb): the stdin loop. `read_scalar` returns one Unicode
  scalar at a time, `write_scalar` prints ASCII text and digits, and
  `main() -> i32 ! Error` returns `Ok(moves)`.

Keys: `w`, `a`, `s`, `d` move the tiles; `q` quits; end of input ends the game.
Any other key (including the newline after a move) is ignored. A move that
changes nothing prints `No tile moved.` and does not spawn a tile. The game has
no win or loss detection; it stops when input ends or `q` is entered.

The project declares `[host] profile = "cli"` with `read_scalar` and
`write_scalar` from `memobits:console`. Run it from the repository root with
input redirected from a file or pipe:

```sh
printf 'a\nw\nd\ns\nq\n' | cargo run -p memobits-cli -- run --project examples/games/game2048/project.toml
cargo run -p memobits-cli -- build --project examples/games/game2048/project.toml
printf 'd\nq\n' | cargo run -p memobits-cli -- run examples/games/game2048/target/memobits/app.wasm --project examples/games/game2048/project.toml
```

The artifact run needs the same `--project` argument so the CLI host profile
applies. Compare with `cargo run -p memobits-cli -- exec ...` for Wasmtime.

## Tests

`test fn` items in `src/logic.mb` check a two-tile merge, the score increment for
a four-tile row, moves in three directions through rotation, and spawning one
tile.

```sh
cargo run -p memobits-cli -- test --project examples/games/game2048/project.toml
```

The report ends with:

```text
test result: ok. 4 passed; 0 failed; 0 filtered out
```

## Expected output

The documented run uses no input: stdin is closed, so the game shows the
starting board and then ends at EOF. The seed is fixed, so the two starting tiles
are always the same. Source and standalone Wasm runs print exactly the following
on stdout, with empty stderr:

```text
4 . . . 
2 . . . 
. . . . 
. . . . 
Score: 0
Move (w/a/s/d): 
Game over. Moves: 0
Result: Ok(i32(0))
```
