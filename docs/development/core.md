# V3 · Portable Core applications

The baseline is [V2](owners.md), code `483e1a86` with documentation at
`8fd7beb3`. V3 adds one built-in operation and extends two local source
packages. It keeps the CLI and browser hosts, artifact versions, existing
UTF-8 views, insertion-ordered maps and Queue contracts. It introduces no
clock or filesystem dependency and makes no ABI stability commitment.

The [portable manifest](../../crates/memobits-core/portable/project.toml)
retains all 61 prior export names and targets and adds 36. The
[Unicode manifest](../../crates/memobits-core/unicode/project.toml) grows
from six to ten. These counts include named types and constructors.
Methods on existing types are additional. The [language inventory](../language/feature-inventory.md)
links each family to maintained tests or runnable projects.

## Start with a workload

[Stream report](../../examples/apps/stream-report/README.md) reads a sensor
batch seven bytes at a time across a leap-day midnight. It checks names,
duplicate fields, sample ranges and timestamp order. After validating the
root it emits JSON with a mean of 42, a peak of 44 and 250 elapsed
milliseconds. Varying the chunk size from 1 to 64 tests splits inside
scalars, numbers, escapes and timestamps. The report uses running statistics
for the sample count and peak and integer quotient and remainder for exact
percentage rounding.

[Cargo index](../../examples/apps/cargo-index/README.md) imports binary
adjustments into a table of port names. It explicitly folds keys, checks
signed stock deltas and annotates wire errors with record numbers.
The partially updated index stays local until the entire batch succeeds.
İzmir finishes at 42 and Iğdır at 6. Both programs use one 64 KiB fixed
heap page. Static data and stack pages are additional.

From the repository root, build the default tools and run each application.

```sh
cargo build --locked -p memobits-cli -p memobits-runner
for app in stream-report cargo-index; do
    target/debug/mb test --project "examples/apps/$app/project.toml"
    target/debug/mb run --project "examples/apps/$app/project.toml"
done
```

Use the [Cargo index manifest](../../examples/apps/cargo-index/project.toml)
as a template. Adjust the relative source paths to the application. Use
`use portable;` to enable methods and import named types separately.
For example, `use portable::{BinaryCursor, ContextError};` brings two
public types into scope. The `uc` alias is independent. Rebuild the tools
before upgrading either package. Earlier compilers lack `try_push_str`.
For distributed builds keep the application, source dependencies, Unicode
assets and chosen tool pair together. Standalone outputs need no source files.

## Changes from V2

| Application need | Earlier approach | V3 operation and acceptance evidence |
| --- | --- | --- |
| Process JSON larger than one input chunk | Hand-code document grammar around `quoted_string` and integer scans | [JsonReader and JsonWriter](json-stream.md) track grammar and absolute byte offsets. A writer can retry after draining the buffer. The tests relay 4,096 elements through a two-byte buffer. |
| Transfer variable-length records | Track offsets manually beside fixed-array byte operations | [BinaryBuffer and BinaryCursor](../../crates/memobits-core/byte-io.md#portable-variable-length-records) reserve whole fields and commit a read only after success. Tests include malformed and nonminimal varints, signed extrema and UTF-8 across scratch boundaries. |
| Preserve the first failure across layers | Convert to a numeric error at each boundary | [ContextError](../../crates/memobits-core/portable/README.md#error-context-and-recovery) keeps the origin inline and reports truncated context. `option_or_else` and `result_recover` run only the selected callback. |
| Bound allocations | Trap when `push_str` cannot grow | [try_push_str](../../examples/guide/src/text.mb) shares the same checked append and exclusive receiver. On failure it returns false and preserves the original text. [Pressure tests](../../crates/memobits-cli/tests/portable_v3.rs) retry after owners drop. |
| Read and render signed identifiers | A nonnegative decimal scanner and application loops | [Integer text](../../crates/memobits-core/portable/src/text.mb) adds whole-string `parse_i64`, `format_i64` and bounded `try_join`. Both signs and bases 2 through 36 include the minimum signed value. |
| Group equivalent labels | Byte equality, optional normalization and ad hoc folding | [Unicode 17](../../crates/memobits-core/unicode/README.md) adds fallible full upper and lower case, default folding and Turkic folding. Built-in equality still compares exact bytes. |
| Reserve a batch of unknown keys | A List allocation per occupied bucket and individual transfers | [Policy tables](hash-table.md) store dense rows. Scoped visits, retain, clear, reserve and append work on tables, sets and u32 wrappers. Append leaves conflicts at the source. |
| Combine geometric and statistical measurements | Reimplement component arithmetic and running moments | [Vec2, Mat2 and RunningStats](math-time.md) cover projection, inversion, sample and population variance, merging and refused updates. |
| Replay timestamps deterministically | Mix timestamp parsing, calendar math and the choice of clock in application code | [Duration and DateTime](math-time.md#calendar-and-durations) accept explicit signed millisecond values and strict UTC text. A clock remains an independently granted host service. |

## Limits and migration

- A JSON reader keeps nesting and one token. A complete escaped event must
  fit the writer buffer. A caller retaining results owns that additional
  memory. Validate `finish()` before publishing a batch. Duplicate key policy
  and binary schema versions belong to the application.
- Logical byte budgets exclude allocator metadata, rounding and peak space
  during growth. A failed field does not undo previously committed fields.
  Use a staged batch for whole-message rollback. Existing infallible
  operations, including Unicode normalization, can still trap.
- Context frames are private application storage. Use `result_map_error`
  to project the error to a public representation at a Component boundary.
  Argument construction, user callbacks and unrelated traps remain the
  caller's responsibility.
- Tables require equal keys to hash alike. Order is unspecified and
  collisions can still make a lookup linear. Use embedded maps when
  insertion order is part of the protocol. [Measurements](hash-table.md#verification-and-measurements)
  include memory limits, code size and workloads where speed did not improve.
- There is no automatic normalization, locale-sensitive casing service,
  collation, general document tree, schema derivation or arbitrary-precision
  number conversion. Linear algebra here covers two dimensions. UTC excludes
  time zones and leap seconds. Floating-point merges can depend on order.

## Reproduce verification

Follow the [workspace checks](../compiler/verification.md#local-and-ci-checks)
and run the following with the default tools. The browser probe needs Node,
Playwright and Chromium. The [Unicode verifier](../../crates/memobits-core/unicode/README.md)
also takes a separate directory of digest-pinned UCD inputs. Checked-in
tables suffice for normal builds and workspace tests.

```sh
cargo test --locked -p memobits-cli --test portable --test portable_v3
target/debug/mb test --project crates/memobits-core/portable/project.toml
target/debug/mb test --project crates/memobits-core/unicode/project.toml
target/debug/mb test --project benchmarks/hash-growth/project.toml
bash docs/compiler/tools/v3-matrix.sh
```

The [matrix](../compiler/tools/v3-matrix.sh) runs the source and builds
one Core file and a separate Component per case. It removes the temporary
sources before running Wasmi, Wasmtime, Component and a real Chromium page
and Worker. The browser [probe](../../crates/memobits-runner/web/browser-probe.mjs)
checks repeated calls and rejects calls after close. Each Core digest must
match the descriptor and both browser contexts. Component packaging has
its own bytes. The [additional program](../compiler/tools/v3-cases.mb)
checks operations beyond the two application paths. [JSON pressure](../../crates/memobits-cli/tests/fixtures/portable/json_pressure.mb)
and [codec pressure](../../crates/memobits-cli/tests/fixtures/portable/codec_pressure.mb)
hold live allocations through recursive calls and retry after unwinding.
The latter checks all four Unicode conversions under allocation pressure
and a successful Turkic fold on the same instance after release.

Independent review yielded four regression cases. An extra continuation
after a four-byte scalar ending at scratch byte 255 must report byte 256.
A matrix with rows `(1e308, 0)` and `(1e308, 0.25)` must retain the finite
inverse entry 4. A closed JSON writer must reject a malformed number with
the state error. For readings 79, 29, 1 and 17, the exact mean 31.5 must
round to 32. The paired tie 30.5 must round to 30. A separate one-byte
JSON differential run agreed with Python on 193 accepted and 287 rejected
inputs within the shared grammar. This exploratory corpus was temporary.
