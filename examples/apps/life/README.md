# life

Game of Life (B3/S23) and HighLife (B36/S23) on an 8x8 torus, `[host.cli] allocator = "fixed"`.

Features exercised: nested `const` arrays as rule tables (`BIRTH[rule][n]`), bit rows in
`array<u32, 8>`, a type alias, `share`/`borrow` array params, `u32?` with `is_some`/`is_none`,
numeric suffixes, `write_str` with interpolated counts. A glider returns to its start after 32 generations
on the torus; HighLife's B6 rule is checked against Life.

Run from the repository root.

```sh
cargo run -p memobits-cli -- run --project examples/apps/life/project.toml --allow console
cargo run -p memobits-cli -- build --project examples/apps/life/project.toml
cargo run -p memobits-cli -- run examples/apps/life/target/cli/life.wasm --allow console
```

## Tests

`test fn` items check this project. `mb test` runs each one in a fresh instance; `mb build` and `mb run` leave them out of the artifact.

```sh
cargo run -p memobits-cli -- test --project examples/apps/life/project.toml --allow console
```

The report ends with this summary line (checked by `crates/memobits-cli/tests/examples_documented.rs`):

```text
test result: ok. 8 passed; 0 failed; 0 filtered out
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
Result: Ok(i32(0))
```
