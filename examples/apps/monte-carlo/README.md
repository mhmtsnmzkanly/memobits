# monte-carlo

Monte Carlo estimation of pi plus histogram and running-statistics helpers.

Modules: `rng` (SplitMix64 and xorshift64), `stats` (`Histogram`, Welford `Running`),
`pi` (quarter-circle sampling, closure-based integration), `main`.

Features exercised: `pub extend` methods with `share self`, `List<u32>` bins, closures
(`fn(x) => x * x`), u64 `wrapping_*` and shifts, numeric suffixes, float interpolation
(`{est:.4}`), `write_str`. SplitMix64 is checked against its reference first output
for seed 0 (`0xE220A8397B1DCDAF`); all seeds are fixed.

Run from the repository root.

```sh
cargo run -p memobits-cli -- run --project examples/apps/monte-carlo/project.toml --allow console
cargo run -p memobits-cli -- build --core --project examples/apps/monte-carlo/project.toml
cargo run -p memobits-cli -- run examples/apps/monte-carlo/target/cli/monte-carlo.wasm --allow console
```

## Tests

`test fn` items check this project. `mb test` runs each one in a fresh instance; `mb build` and `mb run` leave them out of the artifact.

```sh
cargo run -p memobits-cli -- test --project examples/apps/monte-carlo/project.toml --allow console
```

The report ends with this summary line (checked by `crates/memobits-cli/tests/examples_documented.rs`):

```text
test result: ok. 11 passed; 0 failed; 0 filtered out
```

## Expected output

Source and standalone Wasm runs print exactly the following on stdout, with empty stderr (this is checked by `crates/memobits-cli/tests/examples_documented.rs`).

```text
samples=20000 inside=15685 pi~3.1370
bin 0: 4047
bin 1: 4034
bin 2: 3958
bin 3: 3982
bin 4: 3979
mean=0.499 variance=0.084 total=20000
Result: Ok(i32(0))
```
