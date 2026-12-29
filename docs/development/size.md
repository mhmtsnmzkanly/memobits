# Measuring Wasm artifacts

Run these commands from the repository root with `mb` on the path.

```sh
mb build --core --project examples/guide/project.toml --output target/guide.wasm
mb size target/guide.wasm
mb build --core --function-names --project examples/guide/project.toml --output target/guide-named.wasm
mb size target/guide-named.wasm --json > target/guide-named.size.json
```

Keep `target/guide-named.json` intact. It is the artifact locator used by
the native runners. Redirect a JSON size report to a different path, such
as `target/guide-named.size.json`. Shell redirection truncates the destination
before `mb size` starts. If a locator is lost, restore the complete artifact
set from a trusted backup or rebuild to a fresh output name.

The command validates and reads one Core module or Component without
instantiating it. The input file is the complete measurement boundary.
Adjacent JSON, WIT, detached debug files, external packages and compressed
transfer sizes are excluded. Stored data bytes do not measure runtime heap
usage. Memory declarations report initial and maximum pages and bytes per
page. An absent maximum appears as `null` in JSON.

## Reading the report

* `total_bytes` equals `header_bytes` plus the sum of immediate section
  totals. Offsets start at zero for each module or Component. Section totals
  include the section id and original encoded length as `framing_bytes`.
  The rest is `payload_bytes`. Type, import, code and data sections follow
  this same rule.
* A custom payload includes the length-prefixed section name and
  `custom_data_bytes`. A bundled package's nested Core total is already
  inside those data bytes along with its version, package name, export list
  and length fields. Nested Components and Core modules are also already
  counted in their enclosing sections. Use `nested` for a breakdown.
* The code payload equals `function_count_bytes` plus all defined
  functions' `length_prefix_bytes` and `body_bytes`. Each body includes the
  local declaration vector and final end instruction. Functions appear in
  descending body size, with ties ordered by Core index. Imported functions
  shift these indices and have no local body.
* `exports` contains every export alias for a body. The independent `name`
  comes from the standard Core name section. An unnamed unexported body
  appears as `<private name unavailable>` in text and has a null name and
  empty exports in JSON. Use `mb build --function-names` when private names
  are useful. Names can reveal implementation details and increase the
  custom section total. Measure the actual shipping build separately.

Inputs must be regular files of at most 128 MiB. Reports allow 16 nested
levels and 250,000 records across sections, imports, defined memories,
function bodies, function names and function exports. The reader checks
the version 1 package envelope and validates the embedded Wasm. It does
not link packages or check their interfaces against an application.

## Code selection and publication

The compiler makes several different selections. A source dependency can
bring more declarations into analysis than the public names that the client
imports. After checking the program, emission follows reachable functions
from the entry or library exports. The selected functions determine runtime
helpers, memory, static data and diagnostics. Calls in branches known to be
unreachable can still enlarge an ordinary build. A separately shipped Web
SDK, native runtime or bundled binary dependency has its own size boundary.

1. **Qualified calls.** A selected source export can be used inside a cast or
   tuple. The old resolver missed the qualified call in
   `portable::sin(1.0) as i32` and reported TE009. The
   [cold and edited regression](../../crates/memobits-compiler/tests/qualified_package.rs)
   also checks nested tuples and refusal of unselected exports.
2. **Unreachable calls.** `--optimize` may now eliminate a constant branch
   with a direct numeric call. It follows transitive dependencies first.
   Unknown callees, host imports and data or allocation dependencies still
   block this automatic choice. Required grants remain observable.
3. **Runtime helpers.** An integer interpolation can omit the decimal float
   converter. A list can omit the owned range copier. See the
   [selection rules and cache checks](../compiler/runtime-helpers.md).
4. **Trap locations.** Use `--split-debug` to publish stripped Wasm and a
   separate map. Supply `--debug-file` explicitly on native execution.
   The map can contain source text. Keep it private and use trusted maps.
   The [digest checks](../../crates/memobits-runner/README.md#detached-trap-locations)
   detect mismatches and corruption. They cannot authenticate the author.
5. **Unused local calculations.** The scalar pass follows dependencies
   through single assignments to immutable primitive locals. It preserves
   potentially failing operations, calls, mutable state and ownership effects.
   See the [planner](../compiler/optimization-planner.md) for scope and costs.
6. **Inspection.** `mb size` measures the emitted bytes. Compare the real
   delivery file with a second build using `--function-names` when you need
   private labels. The latter includes additional metadata.

To reproduce the selection probes, use two default release tools. The
[driver](../../benchmarks/development/alpha/codegen.py) builds in temporary
directories. It runs each Core artifact in both candidate engines, runs
Components with Wasmtime, and checks the three applications against their
documented output. It requires identical public bytes for split and stripped
output. Ten pairs follow three warmups in alternating order. Build times
include process launch. Wasmi run times include fresh process and engine
startup. These short timings do not isolate the guest.

```sh
python3 benchmarks/development/alpha/codegen.py --before "$old/mb" --after "$new/mb" > codegen.json
```

### Linux release comparison

The reference is `ea9ac84f`, the candidate is `a9ff85ce`. Both use the same
portable sources. Tables give raw file bytes. The first table compares
`--core --optimize` and shows defined bodies, including runtime helpers.

| Input | Before | After | Bodies before → after | Candidate with split debug |
| --- | ---: | ---: | ---: | ---: |
| Return 42 | 105 | 105 | 1 → 1 | 105 |
| Unreachable portable sine | 7,892 | 166 | 6 → 1 | 166 |
| List of i32 | 1,525 | 1,415 | 5 → 4 | 1,220 |
| Integer interpolation | 2,303 | 1,948 | 9 → 6 | 1,556 |
| Boolean interpolation | 2,346 | 1,624 | 9 → 4 | 1,224 |
| Fixed precision float | 4,786 | 3,998 | 17 → 12 | 3,586 |
| Unused immutable chain | 137 | 105 | 1 → 1 | 105 |

Without `--optimize` the unreachable sine still occupied 8,208 bytes on
both builds, and the chain occupied 137. Helper selection also applied to
ordinary builds. For the sine probe, median Wasmi process time changed
from 2.54 to 1.93 ms and build time from 18.70 to 18.92 ms. A removed
function can reduce startup costs even though its body never executed.

| Application with `--optimize` | Core before → after | Component before → after | Public Core after split | Private map |
| --- | ---: | ---: | ---: | ---: |
| PID Robot | 41,994 → 41,419 | 42,771 → 42,196 | 28,777 | 12,700 |
| XOR MLP | 14,598 → 14,488 | 14,964 → 14,854 | 10,007 | 4,539 |
| Stream Report | 86,326 → 86,216 | 86,383 → 86,273 | 63,224 | 23,049 |

Splitting trades smaller public files for separate storage and a small
envelope overhead. In PID Robot the combined size is 41,477 bytes. Keep
the public Wasm and its own locator together when moving a build. Use
the separate map only with that exact artifact.
