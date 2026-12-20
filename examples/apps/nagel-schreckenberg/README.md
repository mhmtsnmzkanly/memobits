# nagel-schreckenberg

Nagel-Schreckenberg highway traffic cellular automaton on a 30-cell ring (`[host.cli] allocator = "fixed"`).
Each step applies the four rules in parallel: accelerate, brake to the gap, random slowdown, move.

Features exercised: `type` + `pub extend` with `share self`, `const` sizes, array aliases and
`[-1; LEN]` repeats, `wrapping_mul`/`wrapping_add` LCG, `char as u32`, numeric suffixes,
`write_str`/`write_scalar`. Digits show car speed, `.` is an empty cell.

Run from the repository root.

```sh
cargo run -p memobits-cli -- run --project examples/apps/nagel-schreckenberg/project.toml --allow console
cargo run -p memobits-cli -- build --core --project examples/apps/nagel-schreckenberg/project.toml
cargo run -p memobits-cli -- run examples/apps/nagel-schreckenberg/target/cli/nagel-schreckenberg.wasm --allow console
```

## Tests

`test fn` items check this project. `mb test` runs each one in a fresh instance; `mb build` and `mb run` leave them out of the artifact.

```sh
cargo run -p memobits-cli -- test --project examples/apps/nagel-schreckenberg/project.toml --allow console
```

The report ends with this summary line (checked by `crates/memobits-cli/tests/examples_documented.rs`):

```text
test result: ok. 11 passed; 0 failed; 0 filtered out
```

## Expected output

Source and standalone Wasm runs print exactly the following on stdout, with empty stderr (this is checked by `crates/memobits-cli/tests/examples_documented.rs`).

```text
cars=6 p=20%
0....0....0....0....0....0....
.1....1....1...0.....1....1...
...2....2....2.0......1.....2.
.3....3....3..1.1.......2.....
.....4....4..2.1..2........3..
.4.......4..20...2...3........
.....4.....20.1.....3....4....
5.........50.1..2.......4.....
flow=105
sparse flow=960 dense flow=500
Result: Ok(i32(0))
```
