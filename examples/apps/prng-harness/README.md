# prng-harness

Three PRNGs (xorshift32, SplitMix64, PCG32) checked against published reference
outputs, plus a small property-style test harness (closure properties, seeded
case generation, Fisher-Yates shuffle, insertion sort via `List::insert`/`remove`).

Features exercised: `pub extend` methods with `share self`, associated `new`, `u64`
`wrapping_mul`/`wrapping_add`/`wrapping_neg`, numeric suffixes, closures passed as
`fn(u32) -> bool`, `is_some`/`is_none`, `List`, `write_str`/`write_scalar`.

Run from the repository root.

```sh
cargo run -p memobits-cli -- run --project examples/apps/prng-harness/project.toml --allow console
cargo run -p memobits-cli -- build --core --project examples/apps/prng-harness/project.toml
cargo run -p memobits-cli -- run examples/apps/prng-harness/target/cli/prng-harness.wasm --allow console
```

## Tests

`test fn` items check this project. `mb test` runs each one in a fresh instance; `mb build` and `mb run` leave them out of the artifact.

```sh
cargo run -p memobits-cli -- test --project examples/apps/prng-harness/project.toml --allow console
```

The report ends with this summary line (checked by `crates/memobits-cli/tests/examples_documented.rs`):

```text
test result: ok. 11 passed; 0 failed; 0 filtered out
```

## Expected output

Source and standalone Wasm runs print exactly the following on stdout, with empty stderr (this is checked by `crates/memobits-cli/tests/examples_documented.rs`).

```text
xorshift32: 270369
pcg32: 2707161783
failures: 15
sorted first: 1
sorted last: 9
Result: Ok(i32(42))
```
