# V2 · Composite ownership and memory

V2 implements more of the existing [composition rule](../language/rules.md#7-ownership-and-references)
inside a program. It follows the [Beta checks](beta.md) at `eb890ce3`.
The release binaries used for the baseline report `cfc70921`. The intervening
commit changed documentation only. Internal moves do not change any public
package, Component or host signature.

## What an application can do

A dispatch service can now keep a fixed routing index and two growable
queues in one value. Each parcel owns its text and a box. The service
borrows a depot to inspect the queue, lends it exclusively to remove a
parcel, then moves the entire depot. See the [runnable guide](../../examples/guide/src/ownership.mb)
and the [generic dispatch program](../../crates/memobits-cli/tests/fixtures/owner_composition/dispatch.mb).

| Operation | Previous behavior or workaround | V2 behavior and check |
| --- | --- | --- |
| Return `Depot { order: array<u32, 2>, lanes: array<List<Parcel>, 2> }` | LE900 on mixed fields. Keep unrelated locals in sync. | Move, reborrow and replace a job in a boxed generic depot. Both allocators run the dispatch case. |
| Return a record that owns only a tuple, then read `pair.0.0` | Some complete transfers failed. The lexer could read adjacent indices as a decimal. | Whole owners compose in both nesting orders. [Tuple checks](../../examples/guide/src/tuples.mb) exercise projections and destructuring. |
| Pass `ship(make(), ["a".concat("b")], n)` | Bind the Box, text and List separately to satisfy different call and initializer checks. | [Arguments](../../crates/memobits-cli/tests/fixtures/owner_composition/arguments.mb) covers direct calls, function values, blocks, branches and a return while evaluating the third argument. |
| Initialize a field with `relay(input)?` or `row.label()` | Some successful payloads and method results still failed during lowering. | [Payloads](../../crates/memobits-cli/tests/fixtures/owner_composition/payloads.mb) moves the result into fields, tuples, calls and variants. Missing input or suffix exits early. |
| Move a mutable parameter and initialize it again, or assign through `share` | The backend could treat the parameter as a borrowed address or leave the old allocation live. | [Replacement](../../crates/memobits-cli/tests/fixtures/owner_composition/reassignment.mb) checks the old and new values over 2,048 iterations. |
| Fail while constructing a batch | An earlier temporary could lose its release path. An inferred aggregate with a diverging operand could fail lowering. | [Exits](../../crates/memobits-cli/tests/fixtures/owner_composition/exits.mb) exercises partial arrays, records, tuples and propagated errors. |
| Keep a job when a queue cannot grow | A fresh item could depend on the success path for cleanup. | [Refusal](../../crates/memobits-cli/tests/fixtures/owner_composition/refusal.mb) recovers the item and checks the old collection. The allocator tests also discard rejected record and enum payloads. |
| Cancel work with a fixed index and owned List | The mixed record could fail before the task ran. | [Cancellation](../../crates/memobits-cli/tests/fixtures/owner_composition/task.mb) checks cancellation before polling, while pending and after completion. |

## Where the release obligation lives

The [shared predicate](../../crates/memobits-ir/src/owner_model.rs) classifies
inline fields and memoizes repeated definitions. A zero-length array has no
live elements. List and Box descriptors stop inline traversal. Their live
contents still need cleanup. The editor and compiler accept the supported
record layouts and still reject address-space overflow.

Lowering evaluates written operands in order. When a later operand can
exit, an earlier owner lives in a tracked local until the final transfer.
An early exit releases only initialized values still owned by that scope.
A successful move clears the old descriptor. A discarded fresh tuple must
itself be released. Discarding a block that only names an outer local
leaves that binding available. A mutable owned parameter may be initialized
again after moving out. Assignment through a mutable reference retains the
reference, updates the referent and releases its previous contents.

The [Wasm allocator tests](../../crates/memobits-wasm/src/tests.rs) inspect
live blocks inside a test instance. They cover repeated calls, discarded
temporaries, replacement, direct IR stores, recursive owners, allocation
refusal and partially initialized values. A fixed heap reserves one 64 KiB
heap page in these tests. Stack, static storage and allocator metadata
also count towards the instance's memory. A freed block may stay in the
free list. The live-block check distinguishes reuse from a leak.

The [cleanup planner](../compiler/architecture.md#recursive-owner-release)
uses private release and clear helpers for recursive types and large
repeated subgraphs. It drains pending elements without allocating per
node. This limits generated code at the cost of helper calls. It does
not bound the number of live objects or the time to destroy them.

## What remains restricted

- Moving a projected owner out of a live named aggregate remains invalid.
  Destructure the complete owner or use an operation such as `replace`.
  A fresh temporary and a consuming receiver have separate transfer rules.
- No conflicting exclusive loans, mutation through a read-only reference,
  access after move or escaping temporary reference is enabled.
- Inline type cycles, frame and address-space limits, allocator capacity
  and existing [export restrictions](../language/known-limits.md#engine-and-tooling-boundaries)
  still apply. The cleanup tests concern normal exits, explicit errors and
  cancellation. They imply no recovery or unwinding guarantee after a trap.
- The matrix below is finite. Adding a new producer, consumer or storage
  form still requires separate lifetime and backend evidence.

## How to reproduce

Run the [workspace and profile checks](../compiler/verification.md#local-and-ci-checks)
in order. Use the default native tools for the browser comparison. The
browser script needs Node with Playwright and Chromium. The graph comparison
uses GNU time and two optimized Linux executables. Set `previous` to the
absolute path of the baseline release executable before running it.

```sh
cargo test --locked -p memobits-cli --test owner_composition
cargo test --locked -p memobits-wasm --lib
cargo build --locked -p memobits-cli -p memobits-runner
target/debug/mb test --project examples/guide/project.toml
bash docs/compiler/tools/owner-matrix.sh
cargo build --release --locked -p memobits-cli -p memobits-runner
python3 -B docs/compiler/tools/owner_graphs.py "$previous" target/release/mb
```

The [composition test](../../crates/memobits-cli/tests/owner_composition.rs)
wraps a newly concatenated String three times. Each position independently
selects a fixed array, a record with an inline array, a Box, a tuple with
another fresh String or a List. Each program returns the value, forwards
it through an owned argument, reads its length and releases it 768 times.
On the baseline all 125 programs failed before execution. First diagnostics
were TE017 in 101 cases, SE002 in 10, LE900 in 10 and TE018 in four.
These counts attribute only the first diagnostic in each program.
V2 executes all 125 with one fixed heap page. Thirteen separate negative
cases expect BE001, BE005, TE017 or TE022 and verify that no Core file
is written.

The [body cache regression](../../crates/memobits-wasm/src/tests.rs) changes
the interpolation parts in valid IR while holding the formatter signature
constant. Before the fix a cached body still called cleanup helpers at
their old indices. A cold build and the cached result differed. Now the
test compares complete outputs, validates and runs each module, switches
back, and requires full body reuse on an unchanged repeat.

## Local verification at `483e1a86`

Ubuntu 24.04.5 x86-64, Ryzen 9 9950X, Rust 1.99.0, Wasmi 2.0.0,
Wasmtime 38.0.4. The [local gates](../compiler/verification.md#local-and-ci-checks)
ran serially with `--locked`, `CARGO_BUILD_JOBS=3`, `CARGO_INCREMENTAL=0`,
`CARGO_PROFILE_TEST_DEBUG=0` and `CARGO_PROFILE_DEV_DEBUG=0`.
All rows below exited successfully. The two profiles cover overlapping tests.

| Check | Result |
| --- | --- |
| Format, workspace check, Clippy on all targets with warnings denied | Passed |
| Default workspace | 2,978 passed. The one ignored extended workload passed separately. |
| CLI and runner without default features | 1,651 passed. The same extended workload passed separately. |
| Guide | 431 passed in each profile. Source and standalone runs returned 42. The default profile ran Core on both engines and the Component. The light profile rejected the Component. |
| Guide test artifact | Two builds compared byte for byte. Both standalone test runs passed. SHA-256 `c8e32515cd051fd181f5639c0738adade4381b9d354604850bf0013b37ec632c`. |

To run the extended case after the workspace tests, use
`cargo test --locked -p memobits-cli --test fixed_memory_packages extended_fixed_workloads -- --ignored --test-threads=1`.
For the light profile add `--no-default-features` before `--test`.

### Native and Chromium artifacts

The [matrix script](../compiler/tools/owner-matrix.sh) builds each example
from source with a fixed heap. It deletes the temporary source before
running standalone files. Wasmi, Wasmtime, Chromium page and module Worker
use one Core file per program. Each browser context checks the SHA-256,
calls the same instance 101 times and rejects calls after close. All
returned 42, as did the source and a separately built Component. These
guests keep memory private. The browser cannot inspect allocator metadata.
The CLI checks that the fixed memory minimum equals its maximum.

| Program | Core bytes | Core SHA-256 |
| --- | ---: | --- |
| arguments | 10,612 | `adefb4724c161deb9c6750bf0aed88cc52f41000f536a7df59ab74f48e9feb63` |
| dispatch | 11,692 | `cdd6c869498753e247ff970be4edaa4c2d326233e528ec829bdcf25cc56799a4` |
| exits | 8,035 | `a91b891b0e87dbe666bff384a0eb891257343d76bcb5345210db5bf476307c10` |
| payloads | 6,731 | `dbc45227f0de8f01837fbd687049990b35e9bb48da45c94ae62f6c0943df8b85` |
| reassignment | 6,264 | `556e2897ab434d385628513724be153848a9252e98899ee79b8448b52027b890` |
| refusal | 7,904 | `1e57b4b87035d5ca0ece100dc8a89f39b4fc3c2cfb393ead0c8616d151cd07f7` |
| task | 8,304 | `38c3d4bca7ac87086aca6775e143b7b7b433a8e05b67d3911a4937daec3132ee` |

The optimized tools produced the same seven hashes as the debug tools.
The [host matrix](../compiler/tools/host-matrix.sh) completed all 57 commands
with Node 20.20.2, Playwright 1.66.1 and Chromium 161.0.8219.4. This includes
the shared guest, isolated Worker, embedded resources, persistent sessions,
browser UI, GPU and media probes. The GPU checks enable software rendering.
The hardware diagnostic used Xvfb and simulated camera and microphone inputs.
These results establish no physical device or remote deployment coverage.

Both Linux release ZIPs passed checksum, extraction and installation checks.
The [installation runner](../../benchmarks/development/verify/README.md)
with Chromium and compatibility checks passed 28 groups for the default
pair and 21 for the light pair. The Inventory guest had the same digest
in both, `07d6901079ef3a9044345cb81d96fef90a871cbfe3180f5089dfe28e2aef3484`.
The default preview restored a saved UTF-8 note after reload. No remote CI,
other OS or release publication is implied by these local checks.

## Compatibility and cost

The [equivalence script](../compiler/tools/equivalence.sh) ran against the
same 66 example projects from `eb890ce3` in both passes. It built each test
artifact twice in separate processes. Check, run, test, build, standalone
run and byte comparison succeeded for every project. All exit codes,
diagnostics and execution outputs matched the baseline. Standalone
`analyze` and `ownership` still exited 1 for 61 individual entry files in
each snapshot. These file-level commands lack the full project context.
The only differing transcripts were size reports.

| Outputs on identical sources | Baseline bytes | V2 bytes | Smaller | Larger | Same hash |
| --- | ---: | ---: | ---: | ---: | ---: |
| 66 application builds | 1,976,219 | 1,972,688 | 10 | 6 | 50 |
| 66 test builds | 3,379,547 | 3,374,520 | 11 | 5 | 50 |

The largest relative application increase was ASCII Flow, up 342 bytes
(1.63%). Semver Resolver gained 561 bytes. Markdown shrank by 2,748 bytes.
Rebuild and compare your own workload before budgeting space.

The default tool pair also passed ten reader and package checks in each
direction using the installation runner's `smoke` and `rehearse` functions.
Each writer used its own source snapshot. The earlier writer built the
425-test guide for the V2 reader. The V2 writer built the 431-test guide
for the earlier reader. The checks run the built examples, inspect their
companion files, exercise frozen readers and restore package directories.
The earlier compiler cannot compile the new guide's source.

A separate local rail simulation outside the repository ran four scenarios
with 46,080 riders, 20 fixed heap pages, 128 KiB of stack and a fuel budget
of five billion. Both releases passed its 17 tests. Source, Wasmi, Wasmtime
and Component produced its expected transcript. Both Core artifacts were
62,584 bytes with SHA-256
`4ab79a4edeb6c9fb74cb51621a4803d39694547e8ac8016030be9c18d52c99b4`.
This application is supplementary evidence. The checked-in dispatch and
composition tests are the reproducible acceptance cases.

### Repeated type graphs

The [measurement tool](../compiler/tools/owner_graphs.py) launches a new
release CLI process for each sample. For each compiler and depth it makes
three warmups, then ten measured runs in alternating ABBA groups. Pass
`--samples` with a new CSV path to retain [the individual trials](owner-graphs.csv).
Elapsed time includes process startup, GNU time and file I/O. Peak RSS is the
largest compiler process high-water mark in KiB. The range after each median
is the minimum and maximum in milliseconds. These are local observations.

The List case generates two Lists of the same child type at every level.
The root contains empty Lists. Each measured build runs with a one-page
fixed heap policy. The harness checks result 42 outside the timed build.
The enum case uses two alternatives carrying the same child plus an empty
alternative. It measures only `mb ownership`, without code generation.

| Shape and depth | Baseline ms | V2 ms | Peak KiB before → after | Core bytes before → after |
| --- | ---: | ---: | ---: | ---: |
| List 4 | 12.18 (7.40–15.37) | 8.12 (5.93–15.61) | 13,696 → 14,080 | 4,873 → 4,873 |
| List 8 | 8.25 (6.19–10.61) | 7.82 (5.47–9.81) | 13,952 → 14,080 | 62,956 → 3,835 |
| List 12 | 21.50 (18.16–28.04) | 8.56 (5.36–11.86) | 17,028 → 15,196 | 992,237 → 4,504 |
| List 14 | 58.80 (51.80–82.90) | 14.72 (5.56–22.12) | 28,652 → 18,016 | 3,965,935 → 4,838 |
| Enum 8 | 4.08 (3.15–4.68) | 3.45 (3.15–4.75) | 9,728 → 9,856 | — |
| Enum 12 | 4.86 (4.43–5.90) | 3.36 (2.90–5.14) | 9,728 → 9,856 | — |
| Enum 16 | 30.67 (28.71–36.58) | 4.05 (3.23–4.47) | 9,728 → 9,856 | — |

At depth 14 the List module shrank from 3,965,935 to 4,838 bytes.
The depth-four module kept its original size. On smaller graphs, peak RSS
rose by 384 KiB at depth four. Enum checks improved most at depth 16
with 128 KiB more peak RSS. The trials do not measure guest throughput
or prove a general speedup. The [allocator and ownership tests](../../crates/memobits-wasm/src/tests.rs)
exercise populated graphs and check actual release behavior separately.
