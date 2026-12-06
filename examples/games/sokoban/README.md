# Interactive Sokoban

A console Sokoban on a fixed 8 x 8 grid. The player pushes boxes onto goals;
the puzzle is solved when no box remains outside a goal. The grid is one
row-major `array<Tile, 64>` with cell `(x, y)` at index `y * 8 + x`.

- [src/sokoban.mb](src/sokoban.mb): `Tile` enum, `Level` struct, `move_sokoban`
  (push and wall rules), `check_victory`, the fixed starting level, and the
  `test fn` items.
- [src/main.mb](src/main.mb): `[host] profile = "cli"` front end. It renders the
  board, reads one key per scalar from stdin, and returns the number of moves.

Keys: `w`, `a`, `s`, `d` move the player; `q` quits; end of input (EOF) stops
the session cleanly. Line breaks are skipped, so each key is one command.

The starting level has the player at the top-left, two boxes on the third row
and two goals on the fifth row. One solution is `dssasdwwdwdss` (13 moves).

Run from the repository root:

```sh
cargo run -p memobits-cli -- run --project examples/games/sokoban/project.toml
printf 'dssasdwwdwdss\n' | cargo run -p memobits-cli -- run --project examples/games/sokoban/project.toml
cargo run -p memobits-cli -- build --project examples/games/sokoban/project.toml
cargo run -p memobits-cli -- run examples/games/sokoban/target/memobits/app.wasm --project examples/games/sokoban/project.toml < /dev/null
```

The piped run ends with `Solved in 13 moves.` and `Result: i32(13)`.

## Tests

`test fn` items check the push rule, the wall block rule, and that the
documented solution solves the starting level.

```sh
cargo run -p memobits-cli -- test --project examples/games/sokoban/project.toml
```

The report ends with:

```text
test result: ok. 3 passed; 0 failed; 0 filtered out
```

## Expected output

The harness runs the program with empty stdin. The first prompt sees EOF, so
the session stops and returns zero moves. Source and standalone Wasm runs print
exactly the following on stdout, with empty stderr:

```text
Sokoban: push both boxes onto the goals.
########
#@     #
# $$   #
#      #
#  ..  #
#      #
#      #
########
Move (w/a/s/d): 
Stopped.
Result: i32(0)
```
