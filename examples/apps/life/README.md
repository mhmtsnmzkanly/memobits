# Cellular automata

Game of Life (B3/S23) and HighLife (B36/S23) on an 8x8 torus, `[host.cli] allocator = "fixed"`.

In [grid.mb](src/grid.mb), `loop index, row in g` reads a row and its
position together. The first nonzero bit mask ends the search. An empty
grid returns `None`.

Features exercised: nested `const` arrays as rule tables (`BIRTH[rule][n]`), bit rows in
`array<u32, 8>`, a type alias, `share`/`borrow` array params, `u32?` with `is_some`/`is_none`,
numeric suffixes, `write_str` with interpolated counts. A glider returns to its start after 32 generations
on the torus; HighLife's B6 rule is checked against Life.

The forest model uses a flat array of 64 byte states, four neighbours
and hard edges. A seeded LCG drives planting and ignition. Both boards
use one renderer with read-only closures. The corner test contrasts the
two boundaries at 100 percent spread. The report shows the initial forest,
two updates, then the final state after burnout. Steps count only updates
after the second snapshot.

Run from the repository root.

```sh
cargo run -p memobits-cli -- run --project examples/apps/life/project.toml --allow console
cargo run -p memobits-cli -- build --core --project examples/apps/life/project.toml
cargo run -p memobits-cli -- run examples/apps/life/target/cli/life.wasm --allow console
```

## Tests

`test fn` items check this project. `mb test` runs each one in a fresh instance; `mb build` and `mb run` leave them out of the artifact.

```sh
cargo run -p memobits-cli -- test --project examples/apps/life/project.toml --allow console
```

The report ends with this summary line (checked by `crates/memobits-cli/tests/examples_documented.rs`):

```text
test result: ok. 20 passed; 0 failed; 0 filtered out
```

## Expected output

Source and standalone Wasm runs print exactly the following on stdout, with empty stderr (this is checked by `crates/memobits-cli/tests/examples_documented.rs`).

```text
life glider after 6 gens, population 5:
........
........
...#....
.#.#....
..##....
........
........
........
highlife glider after 6 gens, population 5:
........
........
...#....
.#.#....
..##....
........
........
........
forest fire
TTTTT...
TTTT.TTT
TT.TTTTT
..T*T.TT
TT.TT.T.
TTTT.TT.
T.TT.T..
T..TTTTT
--
TTTTT...
TTTT.TTT
TT.#*TTT
..###.TT
TT.#T.T.
TTT*.TT.
T.TT.T..
T..TTTTT
--
TTTTT...
TTTT.###
TT.####T
..###.#T
TT.#T.#.
TTT#.##.
T.##.#..
T..#####
final: trees=21 fire=00 ash=24
steps=14
Result: Ok(i32(0))
```
