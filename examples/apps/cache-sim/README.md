# cache-sim

`use cache;` activates the public extension in [cache.mb](src/cache.mb).
`cache::Cache(sets, ways)` checks the layout before allocating lines.
Trace functions call `c.access(addr)` to update replacement state and
`c.hit_percent()` to read the counters without consuming the cache.

Direct-mapped / set-associative LRU cache hit-rate simulator (`[host.cli] allocator = "fixed"`).

Modules: `cache.mb` (cache record of `array<u32, MAX_LINES>` tags and LRU stamps, `access`, `hit_percent`),
`trace.mb` (sequential, strided and LCG-random address traces), `main.mb` (report via `write_str` with interpolation).
Line size is 16 bytes; `ways == 1` is direct-mapped. Features exercised: numeric suffixes,
`wrapping_mul`/`wrapping_add` for the LCG, `share`/`borrow` records with arrays, early `return`.

Sets and ways must be positive and fit in 64 lines. The hit rate uses `u64`
for both the sum and the scaled numerator.

Run from the repository root.

```sh
cargo run -p memobits-cli -- run --project examples/apps/cache-sim/project.toml --allow console
cargo run -p memobits-cli -- build --core --project examples/apps/cache-sim/project.toml
cargo run -p memobits-cli -- run examples/apps/cache-sim/target/cli/cache-sim.wasm --allow console
```

## Tests

`test fn` items check this project. `mb test` runs each one in a fresh instance; `mb build` and `mb run` leave them out of the artifact.

```sh
cargo run -p memobits-cli -- test --project examples/apps/cache-sim/project.toml --allow console
```

The report ends with this summary line (checked by `crates/memobits-cli/tests/examples_documented.rs`):

```text
test result: ok. 12 passed; 0 failed; 0 filtered out
```

## Expected output

Source and standalone Wasm runs print exactly the following on stdout, with empty stderr (this is checked by `crates/memobits-cli/tests/examples_documented.rs`).

```text
sequential direct: 93%
random direct-mapped: 6%
random 2-way lru: 5%
random 8-way lru: 6%
Result: Ok(i32(0))
```
