# cron

Zero-allocation five-field cron expression parser and next-run calculator (`[host.cli] allocator = "fixed"`).

[Named fields](src/parse.mb) use `if let Some(k)` to recognize a
three-letter month or weekday. Month numbers start at one, while
Sunday has index zero. Unmatched tokens go through numeric validation.

`Time.valid()` checks the Gregorian day, month, positive year and 24-hour
clock before indexing a table or shifting a mask. Invalid inputs make
`matches` false and `next_after` absent. Weekdays repeat every 400 years.
The search stops at the last representable year even when the eight-year
lookahead would extend past it.

Features exercised: `const` month and Sakamoto weekday-offset tables, bitmask
fields (`u64` masks, `1u64 << v`), numeric suffixes (`0u32..64`, `0xDF_u8`),
`write_str`/`write_scalar`, `T ! E` with a derived `CronError`, `T?`,
`is_ok`/`is_err`/`is_none`, stepped inclusive ranges and `?` propagation, `[val; N]` arrays, and Gregorian
leap-year / classic DOM-or-DOW cron semantics.

Run from the repository root.

```sh
cargo run -p memobits-cli -- run --project examples/apps/cron/project.toml --allow console
cargo run -p memobits-cli -- build --core --project examples/apps/cron/project.toml
cargo run -p memobits-cli -- run examples/apps/cron/target/cli/cron.wasm --allow console
```

## Tests

`test fn` items check this project. `mb test` runs each one in a fresh instance; `mb build` and `mb run` leave them out of the artifact.

```sh
cargo run -p memobits-cli -- test --project examples/apps/cron/project.toml --allow console
```

The report ends with this summary line (checked by `crates/memobits-cli/tests/examples_documented.rs`):

```text
test result: ok. 20 passed; 0 failed; 0 filtered out
```

## Expected output

Source and standalone Wasm runs print exactly the following on stdout, with empty stderr (this is checked by `crates/memobits-cli/tests/examples_documented.rs`).

```text
from 2026-12-08 07:06
*/15 * * * * => 2026-12-08 07:15
30 2 * * * => 2026-12-09 02:30
0 8 * * mon => 2026-12-14 08:00
0 0 29 2 * => 2028-02-29 00:00
0 0 13 * fri => 2026-12-11 00:00
0 0 31 2 * => never
61 * * * * => error 3
Result: Ok(i32(42))
```
