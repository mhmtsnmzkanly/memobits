# forest-fire

Forest fire spread model on an 8x8 grid (`[host.cli] allocator = "fixed"`): an LCG plants trees,
fire spreads to 4-neighbours with a given probability, burning cells turn to ash.

Features exercised: `pub extend` with `share self` methods, const arrays (`GLYPHS: array<char, 4>`),
`char as u32`, numeric suffixes, closure (`neighbour_burning`), array aliases passed by `borrow`/`share`,
`wrapping_mul`/`wrapping_add`, `write_str`/`write_scalar`.

Run from the repository root.

```sh
cargo run -p memobits-cli -- run --project examples/apps/forest-fire/project.toml --allow console
cargo run -p memobits-cli -- build --project examples/apps/forest-fire/project.toml
cargo run -p memobits-cli -- run examples/apps/forest-fire/target/cli/forest-fire.wasm --allow console
```

## Tests

`test fn` items check this project. `mb test` runs each one in a fresh instance; `mb build` and `mb run` leave them out of the artifact.

```sh
cargo run -p memobits-cli -- test --project examples/apps/forest-fire/project.toml --allow console
```

The report ends with this summary line (checked by `crates/memobits-cli/tests/examples_documented.rs`):

```text
test result: ok. 11 passed; 0 failed; 0 filtered out
```

## Expected output

Source and standalone Wasm runs print exactly the following on stdout, with empty stderr (this is checked by `crates/memobits-cli/tests/examples_documented.rs`).

```text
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
