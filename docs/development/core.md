# V3 · Portable Core applications

The measurements and export counts below describe the original V3 build.
The [portable package](../../crates/memobits-core/portable/project.toml) subsequently added two named portable exports for 99 total,
validated JSON skipping and key selection, and shorter queue moves. Its
seven standalone cases include [pointer projection](../../benchmarks/development/projection/README.md)
and [ring growth](../../benchmarks/development/ring-reserve/README.md).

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

## Local results for `3d6febaf`

The implementation ran on Ubuntu 24.04.5 x86-64, Ryzen 9 9950X, with
Rust 1.99.0, Wasmi 2.0.0 and Wasmtime 38.0.4. Cargo commands ran one at
a time with `--locked`, `CARGO_BUILD_JOBS=3`, `CARGO_INCREMENTAL=0`,
`CARGO_PROFILE_TEST_DEBUG=0` and `CARGO_PROFILE_DEV_DEBUG=0`.
Browser checks used Node 20.20.2, Playwright 1.66.1 and Chromium 161.0.8219.4.

### Standalone workloads

All five programs returned 42 on the source, both native Core engines,
the separate Component and the same Core bytes in both browser contexts.
Each browser context called the same instance 101 times, checked the
digest and rejected a call after close. No program required an import.
The browser adapter cannot inspect private guest heap usage. The
[CLI regressions](../../crates/memobits-cli/tests/portable_v3.rs) also
parse the memory declaration, verify fixed limits and rerun the two
applications under growable memory.

| Case | Core bytes | Core SHA-256 |
| --- | ---: | --- |
| cargo-index | 121,133 | `db9f9347556ff363c252ca919af2e96f787a35b579e7becb80e9ed50d9fc19d8` |
| stream-report | 82,614 | `a3b35954d266c8ea6b36836815724adc8d32f8e3ca08c34e2e7bdcc38a230fa5` |
| v3-cases | 206,928 | `acfb70034a3fa944c467294046e33bbbaeef1659054e6d355a80176158d8c5f0` |
| json_pressure | 45,035 | `4611fd5b5cb1b4cc7b77b3460f87327c834ccc2ff7b6e190b2f533ab3a09867d` |
| codec_pressure | 95,295 | `c8f00542bc40217ce53381f2f49a8edc0497498300d7c2c9df4a18a0d211ff77` |

The Unicode verifier passed 1,391 grapheme spans, 400,680 normalization
assertions and 12,156 casing assertions. Two standalone guide test builds
matched at 1,012,234 bytes, SHA-256
`fe3c8c56401d3292ac0005b0731dc2f2f74a8241d8ac3e14a98848bbc621d2f8`.
All 432 tests passed on both files.

### Regression and host checks

All rows exited successfully on Linux. The two profiles overlap.
The [local checks](../compiler/verification.md#local-and-ci-checks) use
debug builds for the test suites. Clippy ran with `--all-targets -- -D warnings`.

| Check | Result |
| --- | --- |
| Formatting, workspace check and Clippy | Passed |
| Default workspace, `--no-fail-fast` | 2,981 passed, one ignored by default |
| CLI and runner, `--no-default-features --no-fail-fast` | 1,654 passed, one ignored by default |
| Extended fixed-memory workloads | One additional pass per profile |
| Portable and Unicode source packages | 63 and 3 tests |
| Cargo index and Stream report | 3 and 6 tests |
| CLI smoke in both feature profiles | 432 guide tests per profile. Source and standalone Core runs returned `Ok(42)`. Wasmtime and Component ran with default features. Light rejected Component execution. |
| [Host matrix](../compiler/tools/host-matrix.sh) | 57 commands passed, including shared guests, isolated workers, platform sessions and media probes. |

The first full run exposed a missing dependency in the formatter test's
temporary checkout. [The test](../../crates/memobits-cli/tests/s5_fmt.rs)
now copies both packages including the embedded Unicode data. The table
reports a complete rerun after that fix. The extended workload is run with
`cargo test --locked -p memobits-cli --test fixed_memory_packages extended_fixed_workloads -- --ignored --test-threads=1`.
For the light profile add `--no-default-features` before `--test`.

For the host run build `web_descriptor` with the default tools, then run
the script with an unused output directory. The environment needs the
[host test prerequisites](hosts.md). The hardware check used a virtual
display, software graphics and simulated camera and microphone. These
results cover local Linux execution. Physical devices, other operating
systems and remote CI were outside this run.

```sh
cargo build --locked -p memobits-cli --bin mb -p memobits-runner --bin mb-runtime --example web_descriptor
bash docs/compiler/tools/host-matrix.sh "$PWD" target/debug "$(mktemp -d)/host"
```

### Release tools and compatibility

Build `memobits-cli` and `memobits-runner` with `--locked --release` and
set `MEMOBITS_REVISION` to the full implementation commit. Use the
[installation runner](../../benchmarks/development/verify/README.md)
and [ZIP verifier](../../.github/scripts/package-tools.py) for each profile.
The default and light Linux ZIPs passed checksum, extraction, smoke and
installation tests, covering 28 and 21 installation groups respectively.
Inventory used the same Core SHA-256 in both,
`07d6901079ef3a9044345cb81d96fef90a871cbfe3180f5089dfe28e2aef3484`.
An installed preview restored a UTF-8 note in Chromium after a reload.
The default release CLI reproduced all five Core digests above. The
standalone examples from the hash, math, JSON and byte guides also
returned 42 with their documented imports and setup.

Use the [equivalence script](../compiler/tools/equivalence.sh) with the
same 66 example projects from `8fd7beb3` at the same relative paths.
Supply the absolute CLI path through `MBBIN` and point `ROOT` at the
temporary tree containing `examples` and the two source packages under
`crates/memobits-core`. Use a new output directory for each pass.

| Release CLI | Source packages | Result relative to baseline |
| --- | --- | --- |
| `483e1a86` | V2 | 66 application and 66 test modules |
| `3d6febaf` | V2 | Identical transcripts and all 132 digests |
| `3d6febaf` | V3 | Identical transcripts, 128 identical digests |

All project checks, source executions, test runs, builds, standalone
executions and repeated test builds succeeded. The file-only `analyze`
and `ownership` probes each retained the same 61 nonzero exits on entry
files lacking project context. Both sets of modules kept their total
sizes, 1,972,688 application bytes and 3,392,113 test bytes.

All four changed files were rebuilt to their recorded digests. Comparing
sections recursively, only Core code changed. Reading Parser changed one
byte in its application and four in its test module. The test modules for
Collection Report and Embedded Config changed five and three bytes.
Every difference was the immediate of `i32.const` followed by `i32.store`,
consistent with [type-indexed error identities](../../crates/memobits-wasm/src/layout.rs)
and their [stores](../../crates/memobits-wasm/src/emit/instructions/places.rs).
There was no change to imports, exports, memory declarations or custom
sections. Recompute artifact digests when changing source dependencies.

The [installation smoke tests](../../benchmarks/development/verify/run.py)
and [rollback probes](../../benchmarks/development/verify/compatibility.py)
also passed in both directions with the default tools. Each writer used
its matching guide. The earlier writer built the 431-test source with the
new reader and the new writer built the 432-test source with the earlier
reader. These probes cover Core and Component execution, frozen inputs
and internal, isolated, bundled and external dependency modes. They do
not require the old compiler to understand the new built-in.

### Compile cost

These historical figures explain the follow-up
[source loading optimization](syntax-reuse.md#source-loading). The larger source
package increased the cost for existing clients at `3d6febaf`.
Each row below uses an unchanged V2 project. Run the two optimized
compiler and source-package pairs from separate directories with the
same relative paths. Time a fresh CLI process using GNU time for peak
RSS and a monotonic wall timer around the process. Use two warmups
per side and five measured ABBA rounds, ten builds per side, with a
private cache per project and side for the cached series.

```sh
/usr/bin/time -f '%M' "$mb" build --core --project "examples/apps/$app/project.toml" --output app.wasm
/usr/bin/time -f '%M' "$mb" build --core --project "examples/apps/$app/project.toml" --output app.wasm --cache-dir "cache-$app"
```

| Project | Core bytes, both | Uncached median ms V2 → V3 | Peak RSS KiB V2 → V3 | Exact cache hit median ms V2 → V3 |
| --- | ---: | ---: | ---: | ---: |
| Embedded Config | 8,692 | 87.29 → 151.05 | 19,840 → 20,536 | 44.03 → 101.89 |
| Reading Parser | 7,140 | 50.93 → 112.39 | 15,360 → 17,724 | 46.13 → 106.42 |
| Collection Report | 9,871 | 91.59 → 159.91 | 20,996 → 21,444 | 55.68 → 123.88 |

The RSS column gives the largest uncached reading. Repeating with only
the new compiler and switching the source package increased uncached
medians by 61.20, 62.28 and 59.48 ms respectively. The expanded sources
explain most of the change in this sample. A full body-cache hit still
includes package resolution. The cache is opt-in and some timings were
noisy, especially Collection Report. This is compilation overhead, separate
from [guest hash performance](hash-table.md#verification-and-measurements).
The [source loading checks](syntax-reuse.md#source-loading) cover invalid
unused declarations on warm builds. The [syntax cache](syntax-reuse.md) also reuses successful parses between processes.

## Current API inventory

The [source-derived Core inventory](maturity/core-api.md) lists current
built-in, Core, portable and Unicode signatures with family contracts and test
evidence. The [built-in supplement](maturity/core-builtins.md) covers
compiler-selected collection and byte operations. From the repository root,
run `python3 docs/development/maturity/generate_core_inventory.py --check`
to detect signature drift. Regenerate without `--check` and review the
contracts when an API changes.
