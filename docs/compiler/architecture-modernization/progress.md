# Modernization progress ledger

## Where to resume

Read the [ordered work list](../../roadmap.md#work-list) for priority,
the [language rules](../../language/rules.md) for behavior and the
[verification contract](verification.md) for completion criteria.
Record the revision, exact commands, results and remaining gaps for
each change. A local pass applies only to the tested revision.

- **Roadmap E.** See the [plan](roadmap-e.md), the [optimizer gate](#e4-optimizer-decision)
  and the [Core experiments](#e53-through-e56-core-experiments).
- **Review.** The [WP-09 report](final-report.md) compares main
  `4db2049` and code revision `846965b`. [D3](#d3-optimization-gate) and
  [D4](#d4-physical-library-gate) remain deferred under DG-2.
- **Compiler.** [A1](#a1-owner-transfers) covers the three TE018 cases.
  [A2](#a2-diagnostic-recovery) replaces the F38 name scan and
  [A3](#a3-temporary-receiver-review) records the receiver review.
  [A4](#a4-tuple-transport-design) specifies record-only tuple transport.
  B16 includes the manifest and runtime migration. C1 covers workspace navigation and refactoring.
- **Collections.** Scoped reads, updates and transfer of record and String
  pairs have local test coverage. Core supplies both custom key families and fixed-buffer byte I/O.
  Ordered visits are implemented. Hashing remains conditional.
  See [measurements](#b13-step-8-collection-measurements) and the
  [MEM-01 acceptance review](core-and-collections.md#mem-01-acceptance-review).
- **Earlier work.** The [archive through 2026-12-14](https://github.com/mhmtsnmzkanly/memobits/blob/3075746b784a9487d20a2a5f18ef4608f27e9f04/docs/compiler/architecture-modernization/progress-through-2026-12-14.md)
  preserves the original plan, CI evidence, package history and Core baselines.
  The earlier review covered Phases 1–4 locally. Some FW-07 findings remain
  open. Phases 5 and 6 still require the DG-2 decision.

## Implementation records

### E5.3 through E5.6 Core experiments

Baseline `6a71d2b` ([E5.1–2 CI](https://github.com/mhmtsnmzkanly/memobits/actions/runs/49815878651)).
The [release fixtures](../../../crates/memobits-cli/tests/alloc_layer/measurement.rs)
run against the shipped Rust Core without adding public APIs.

**E5.3 StringBuilder.** Compare the [Markdown join](../../../examples/apps/markdown/src/html.mb)
with just its two appends changed to concatenation. Each line is é😀.
Check the returned owner after moving it, both scalars per line, separators
and total bytes. Empty input yields an empty string. A separate 70,000-byte
append traps with guest heap exhaustion in one fixed heap page.
Keep `string.push_str` and return the owner directly. A distinct builder
with consuming finish would need a consumer for an additional capability
such as recoverable reserve, including an explicit refusal contract.

Each engine reused one instance for three warmups and ten timed calls,
including input setup, verification and cleanup. Values are median / maximum
microseconds on a shared Linux machine. Fuel is from a separate first call.
All joins held two pages. Bytes describe stripped Wasm before exposing memory.

| Lines | Method | Bytes | Wasmi µs | Wasmtime µs | Wasmi fuel | Wasmtime fuel |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| 0 | concat | 4793 | 0.25 / 0.31 | 0.11 / 0.13 | 28148 | 445 |
| 0 | push_str | 4901 | 0.26 / 0.37 | 0.11 / 0.14 | 27042 | 445 |
| 128 | concat | 4795 | 139.36 / 147.26 | 27.35 / 38.70 | 653828 | 418045 |
| 128 | push_str | 4903 | 140.18 / 201.95 | 19.23 / 37.49 | 612759 | 369250 |
| 512 | concat | 4795 | 509.32 / 527.73 | 114.84 / 564.03 | 2535846 | 1668759 |
| 512 | push_str | 4903 | 482.47 / 712.34 | 85.68 / 173.83 | 2344141 | 1468918 |

Appending used less fuel for nonempty inputs and added 108 bytes.
An earlier 128-line run had Wasmtime medians of 27.07 µs for concat
and 35.50 µs for push_str. Timing order is sensitive to host load.

**E5.4 Iterators.** [Diff hunk grouping](../../../examples/apps/diff/src/unified.mb)
needs lookahead from a saved index. The reduced scan reuses indices after
early return and clears owned strings after each of 256 iterations.
Mutating the List before the last use of the scan loan fails with BE005.
The existing visit suite also covers invalidation and cleanup on break
and return. Keep indices here. A future resumable next operation must
hold a read loan on the collection, reject structural changes through
the last live item and release it on early exit. Reopen for a caller
that must retain traversal state beyond an index and a scoped visit.

**E5.5 Math.** Extract [Matrix LU abs_f64](../../../examples/apps/matrix-lu/src/matrix.mb)
and [Neuro Arena clamp_unit](../../../examples/apps/neuro-arena/src/arena.mb)
directly. Both engines preserve negative zero and propagate NaN in these
comparison-based f64 helpers. Test exact binary fractions, both endpoints,
clamping infinities to ±1 and mapping negative infinity to positive
infinity for magnitude. No NaN payload guarantee. Existing signed integer
abs traps at MIN. The matrix helper preserves the sign of zero where
a sign-clearing floating abs would change it. Keep these domain choices
local pending a shared zero, NaN and invalid-bound contract.

**E5.6 Serialization.** [RLE delta](../../../examples/apps/rle-delta/src/series.mb)
uses variable counts and a big-endian checksum on dynamic Lists.
The [fixed frame](../../../crates/memobits-cli/tests/fixtures/alloc_layer/frame.mb)
models one word with a big-endian u16 byte length of four and a big-endian
u32 payload. Check all bytes, every truncated prefix, zero and 65535
lengths, unchanged cursor on failure and successful retry. The reader
preflights the entire six-byte frame and borrows input while exclusively
advancing the cursor. Keep framing in applications until multiple callers
need the same format. This fixture changes neither RLE nor package or ABI
encoding.

All 52 allocation-layer tests passed. Run the six new cases separately
for the table. The scalar math probe uses no memory, the frame uses one
page and lookahead uses two. The latter two verified repeated calls on
both engines with no growth. Clippy passed with warnings denied.

```sh
export CARGO_BUILD_JOBS=1 CARGO_PROFILE_RELEASE_CODEGEN_UNITS=32
nice -n 10 cargo test --locked --release -p memobits-cli --test alloc_layer -- --test-threads=1
MEMOBITS_REVIEW=1 nice -n 10 cargo test --locked --release -p memobits-cli --test alloc_layer -- measurement::markdown measurement::application_math measurement::diff measurement::fixed_frame --nocapture --test-threads=1
nice -n 10 cargo clippy --locked --release -p memobits-cli --test alloc_layer --no-deps -- -D warnings
```

### E5.1 Queue and E5.2 hash indexes

Baseline `f80afca` ([E4 CI](https://github.com/mhmtsnmzkanly/memobits/actions/runs/49815626885)).
Rechecked consumers with `git grep -nE 'Queue|IntMap|IntSet|KeyMap|EqMap|remove\(0\)' -- 'examples/apps/*.mb'`.

**Queue.** Keep the List representation. In [E1.5](#e15-collection-costs)
the bounded u32 ring wrapped four times at 512 entries and beat shifting
on both engines. It cannot grow or return a refused owner.
[Snake](../../../examples/apps/mini-games/src/games/snake/rules.mb)
needs indexed collision checks and tail removal. The
[scheduler](../../../examples/apps/generic-scheduler/src/ring.mb)
overwrites old samples. [Junction](../../../examples/apps/traffic-junction/src/junction.mb)
selects by lane and priority. None can use a strict FIFO unchanged.
For a measured FIFO consumer keep enqueue, try_enqueue, dequeue and visit.
Require wrapped growth to preserve logical order and return the incoming
owner unchanged on refusal. Reuse the [fixed heap and visit tests](../../../crates/memobits-cli/tests/alloc_layer.rs)
for retry, early exit and release, adding split storage cases before switching.
Those tests currently cover the shipping Queue only.

**Map and Set.** Retain linear lookup. The [LRU](../../../examples/apps/lru-cache/src/lru.mb)
promotes on access and evicts by recency. Its five remaining routes fall
in the [small sample](core-and-collections.md#hashing-demand-decision)
where chaining bought no median gain. E1.5 synthetic large misses justify
profiling real key counts first. A future private index must give equal
keys equal hashes for their lifetime and preserve dense insertion order.
Compare forced collisions, deletion, reinsertion and failed rehash with
the linear reference, including return of both owners. No hash contract
or implementation is approved by this review.

### E4 Optimizer decision

Reviewed at `96d9b51` ([E3.3 CI](https://github.com/mhmtsnmzkanly/memobits/actions/runs/49809148786)).
DG-2 stays closed. The [WP-01c review](final-report.md) gives a size
baseline for an older guide. Its test corpus changed. A size difference
between these revisions cannot isolate redundant code. E1.3 and E3.2
measure compiler work. E1.5 measures guest data structures, including the
[512-element miss](#e15-collection-costs). The scan remains linear after removing
call overhead. None establishes a specific pass bottleneck. No owner
approval for Phase 5 has been recorded.

| Deferred package | Evidence to bring back for the [Phase 5 review](work-packages.md#phase-5--verified-optimization-engine) |
| --- | --- |
| 05a | Identify an application, target and reference run. Audit implicit effects and verify identity, invalid IR rejection and source locations before enabling transformations. |
| 05b | Attribute bytes to removable operations on identical inputs and compare lazy branches, overflow, NaNs, signed zero and trap order. |
| 05c | Show hot direct scalar calls and a size budget. Check argument count and order, recursion, stack and fuel. |
| 05d | Attribute cost to checks or aggregate traffic. Prove ranges, provenance and alias safety at boundaries and on failing inputs. |
| 05e | Profile copies, failed allocations and stack pressure independently. Require separate decisions with capped memory, ownership, cleanup and ABI tests. |

Reproduce with optimizations off and on using the same corpus and hosts,
comparing output, diagnostics, traps, bytes, fuel and time. Proceed to
E5 under its independent consumer gate.

### E3.3 Transitive effects

Baseline `435e045` ([E3.2 CI](https://github.com/mhmtsnmzkanly/memobits/actions/runs/49802921247)).
The [M03 fixture](../../../crates/memobits-compiler/tests/effects.rs)
joins possible moves, loans, drops, reads, writes, allocation, host effects,
traps and divergence across all blocks, including unreachable ones.
Operand modes include edge arguments and returns. Account for hidden
descriptor reads, possible releases on growth and transfers on writes.
Direct calls can exhaust the stack. Imports and unresolved calls get all
nine flags, even when one observed caller passes a known function.

For each function take its local flags union the summaries of its direct
targets. Start divergence at true and the other propagated bits at false.
A leaf clears divergence unless it has a possible loop or unknown effect.
A recursive pair retains divergence and shares any allocation by the next
round. A backward block edge conservatively counts as a possible loop.
After scanning instructions, at most F + 1 rounds over F functions and
C calls take O(F × (F + C)) time and O(F + C) space for nonempty graphs.

Six tests passed with `cargo test -p memobits-compiler`, including four
effect fixtures. `cargo clippy -p memobits-compiler --tests --no-deps -- -D warnings`
passed. This test-only model tracks logical IR operations. It cannot
certify backend frame accesses, implicit runtime helpers, aliasing, effect
order or fuel equivalence. WP-05a still requires a complete instruction
audit and proof against the reference path before using any negative fact.

### E3.2 Syntax snapshots and edit experiments

2026-12-16, baseline `0725842` ([E3.1 CI](https://github.com/mhmtsnmzkanly/memobits/actions/runs/49795297212)).
The [parser](../../../crates/memobits-syntax/src/parser/mod.rs) reports
declarations and recovery ranges before import expansion and associated
function rewriting. Production parsing discards the events. The
[test prototype](../../../crates/memobits-syntax/src/parser/snapshots.rs)
keeps original token spans, intervening bytes, errors and the ordinary AST.
A grouped import has one declaration event and two semantic bindings.
Tests cover comments, CRLF, Unicode, subtraction and statement updates,
malformed declarations, nested interpolation limits and the nesting limit.
The initial deep-input run exhausted the default test thread stack. The
test now uses the same 256 MiB stack reservation as the existing nesting
suite and CLI. It still requires an actual nesting diagnostic.

Only a same-width decimal edit in a clean ordinary function is tried
locally. The prototype pads its prefix to preserve original offsets and
falls back on delimiter, lexical, label or diagnostic uncertainty. It
compares ASTs including spans, labels, warnings and diagnostics against
a fresh parse. The isolated cache keys one revision by file identity,
source ID and exact text in one parser mode. It holds at most eight files
of up to 64 KiB each, excludes cancelled updates, evicts old entries and
drops deleted files. The source limit excludes AST and allocator overhead.
Target changes operate on a cloned module before test filtering.

Release Linux results for one generated file of 300 functions, five
warmups and 100 samples per fresh process. The last column is process
peak RSS, including the test harness. Cache timing includes cloning the
module for resolution. These samples exclude semantic analysis and LSP.

| Path | p50 ns | p95 ns | KiB |
| --- | ---: | ---: | ---: |
| Full parse | 236268 | 388336 | 3856 |
| Full parse with events and retained text | 319225 | 362987 | 4164 |
| Local numeric edit | 60815 | 67869 | 3840 |
| Unchanged file cache hit | 57680 | 85272 | 3924 |

Keep the cache and local parser experimental. The complete snapshot costs
more at the median and the narrow edit sample cannot establish a p95
improvement for a real workspace. The [earlier phase timings](compiler-options.md#measurements)
also show semantic work dominates on mini-games. Do not cache semantic
results until the compiler records dependency edges for exports, imports,
visible extensions, generic evidence, Core revision and host settings.
Until then deletion and configuration changes always rebuild semantics.
Completion and rename retain the current parser and UTF-16 span mapping.

The syntax suite passed 175 tests before the final target-selection
fixture. All five snapshot tests then passed, as did Clippy and formatting.
Use the test executable printed by the release build as `probe`.

```sh
cargo test --locked -p memobits-syntax --no-fail-fast
cargo test --locked -p memobits-syntax --lib snapshots
cargo clippy --locked -p memobits-syntax --all-targets
cargo fmt --all -- --check
cargo test --locked --release -p memobits-syntax --lib --no-run
for mode in cold events local cached; do
  MEMOBITS_SYNTAX_PROBE=$mode /usr/bin/time -f 'RSS %M' "$probe" measure_snapshot_paths --nocapture
done
```

### E3.1 IR verification

2026-12-16, baseline `26708c5` ([E2 CI](https://github.com/mhmtsnmzkanly/memobits/actions/runs/49788177009)).
The [phase map](../typed-ir.md#verification-boundaries) records the
existing validation and ownership boundaries. The new malformed-input
test reproduced acceptance of a reversed function span before the fix.
It now exercises nine independent mutations across declaration and operand
spans, entry blocks, signatures and cleanup. All fail structural validation
and two attempts to emit each one return the same errors. Debug builds
also verify the function-value erasure contract before Wasm encoding.
No optimizer pass or source-language rule changed.

Local Linux verification used two jobs and two test threads. A concurrent
rebuild invalidated an IR dependency during the first doctest (E0460).
The sequential rerun passed 713 tests, formatting and Clippy.

```sh
cargo fmt --all -- --check
cargo test --locked -p memobits-ir -p memobits-compiler -p memobits-ownership -p memobits-wasm -p memobits-analysis --no-fail-fast
cargo clippy --locked -p memobits-ir -p memobits-compiler -p memobits-wasm --all-targets
```

### E2 Compiler library

2026-12-16, baseline `d40abbb` ([E1.5 CI](https://github.com/mhmtsnmzkanly/memobits/actions/runs/49779949228)).
The [compiler library](../../../crates/memobits-compiler/README.md) accepts
a package graph, target and source overrides. CLI ownership checks, builds,
test compilation, source execution, external dependencies and LSP requests
share the project phases. The caller still selects exports, prepares
external artifacts, maps trap spans and packages the final module. The
normal dependency tree excludes both engines, the runner and runtime.

Before extraction, the editor called `check_resolved_types` then
`lower_resolved` on every clean project revision. Both ran the semantic
checker. The new successful path calls `lower_resolved_for_check` once
and uses its typed facts to lower. The editor reads that result directly.
Failed checks can still require a type-only pass and control-flow fallback.
Stale editor versions no longer trigger publication. The
[snapshot test](../../../crates/memobits-compiler/tests/snapshot.rs)
uses a virtual manifest, module and six in-memory revisions. It compares
ordered diagnostics, spans and related notes against the former editor
path, including mixed type and ownership failures. The
[LSP suite](../../../crates/memobits-cli/tests/lsp.rs) covers package
dependencies, overlays, version ordering and UTF-16 locations.

The [stdio comparison](../tools/editor_latency.py) sent the same edits
to two debug binaries in ABBA order on Linux. Each session discarded
three warmups, then measured 100 full replacements of a 100-helper file
through diagnostic publication. Across 200 samples per binary the median
fell from 8.97 to 7.98 ms. Nearest-rank p95 rose from 101.81 to 107.49 ms.
The shared host showed substantial scheduling variation. A repeat on an
idle host is needed before claiming a tail latency improvement. No persistent
cache was introduced.

The equivalence script matched stdout, stderr, exit codes and 124 Wasm
hashes across 62 projects. The binary-package codec library and its JSON
sidecar also matched byte for byte. The in-memory test, 383 CLI, 27 fixed
memory package and 18 LSP tests passed. Formatting and Clippy passed.
Keep the baseline binary at `target/e2-base` before rebuilding the CLI.

```sh
cargo build --locked -p memobits-cli
cargo tree --locked -p memobits-compiler -e normal
cargo test --locked -p memobits-compiler
cargo test --locked -p memobits-cli --test lsp --test cli --test fixed_memory_packages --no-fail-fast
cargo clippy --locked -p memobits-compiler -p memobits-cli --all-targets
cargo fmt --all -- --check
python3 -B docs/compiler/tools/editor_latency.py target/e2-base target/debug/mb
MBBIN="$PWD/target/e2-base" bash docs/compiler/tools/equivalence.sh target/e2-e2-base
MBBIN="$PWD/target/debug/mb" bash docs/compiler/tools/equivalence.sh target/e2-mb
diff -qr -x build.log target/e2-e2-base target/e2-mb
```

### E1.5 Collection costs

2026-12-16, baseline `ac3a167` ([E1.4 CI](https://github.com/mhmtsnmzkanly/memobits/actions/runs/49771719408)).
The [scaling test](../../../crates/memobits-cli/tests/alloc_layer/measurement.rs)
fills a collection and performs 2,048 operations on each invocation.
Each engine reuses its own instance for three warmups and ten samples.
Engine setup is excluded. Times include collection setup, result checks
and cleanup. Each cell gives median / maximum microseconds on a shared
Linux host. Bytes are stripped Wasm sizes before adding the test memory
export. All 30 cases retained two pages including one fixed heap page,
without growth or allocation failure. The adjacent repeated replacement
test separately forces refusal under a host cap and success after growth.

| Case | Engine | Bytes | 1 | 8 | 32 | 128 | 512 |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| fifo | wasmi | 3283 - 3284 | 530.1 / 656.6 | 546.1 / 1524.3 | 549.4 / 661.9 | 563.8 / 610.8 | 578.0 / 606.7 |
| fifo | wasmtime | 3283 - 3284 | 97.1 / 3089.7 | 127.2 / 256.5 | 125.1 / 160.5 | 137.2 / 204.2 | 155.2 / 226.5 |
| shift | wasmi | 2109 - 2110 | 145.2 / 4906.5 | 157.3 / 181.7 | 161.2 / 1963.7 | 167.7 / 185.0 | 197.5 / 207.3 |
| shift | wasmtime | 2109 - 2110 | 12.4 / 12.5 | 25.9 / 37.1 | 25.5 / 44.9 | 30.9 / 40.2 | 52.2 / 70.1 |
| ring | wasmi | 2138 - 2139 | 130.8 / 167.1 | 118.5 / 123.6 | 123.4 / 152.4 | 125.8 / 139.2 | 134.3 / 173.4 |
| ring | wasmtime | 2138 - 2139 | 9.4 / 12.2 | 6.7 / 11.5 | 8.9 / 19.8 | 7.5 / 7.6 | 8.9 / 8.9 |
| hit | wasmi | 3261 - 3262 | 175.9 / 191.3 | 433.7 / 452.7 | 1266.0 / 1307.6 | 4862.8 / 5126.2 | 22419.1 / 203491.2 |
| hit | wasmtime | 3261 - 3262 | 12.1 / 25.5 | 24.5 / 37.5 | 88.4 / 184.9 | 332.3 / 458.3 | 1643.2 / 1890.7 |
| miss | wasmi | 3269 - 3270 | 217.3 / 237.9 | 716.9 / 746.6 | 2379.9 / 3393.1 | 9850.8 / 64605.6 | 40510.6 / 277053.9 |
| miss | wasmtime | 3269 - 3270 | 15.5 / 29.2 | 41.4 / 51.0 | 167.8 / 212.9 | 568.0 / 683.0 | 2894.4 / 3090.5 |
| rotate | wasmi | 4472 - 4473 | 616.0 / 650.3 | 1157.0 / 1563.2 | 2829.0 / 2896.0 | 9797.3 / 10121.0 | 40606.8 / 214115.5 |
| rotate | wasmtime | 4472 - 4473 | 117.9 / 165.9 | 171.4 / 209.0 | 348.6 / 1375.0 | 950.6 / 19344.9 | 3621.6 / 3973.8 |

- FIFO checks each dequeued value before fallible insertion. Shift uses
  a List directly and ring overwrites the oldest u32 in a prefilled List.
  Ring won at the first sampled size on both engines, so no crossover
  inside the measured range can be claimed. It omits generic ownership,
  partial occupancy, resizing and fallible growth. Use the shift comparison
  to isolate movement cost. A drop-in Queue needs a separate benchmark.
- Integer map hits cycle through all keys. Misses use fresh keys and rotate
  removes and reinserts the oldest key. At 512 keys, misses cost roughly
  twice as much as hits on Wasmi. The [hash comparison](core-and-collections.md#hashing-demand-decision)
  found an advantage at 256 keys but none at five. These measurements
  do not establish an exact crossover for a generic hash table.
- No application under `examples/apps` directly uses Core Queue, IntMap,
  KeyMap or IntSet in this revision. The scheduler uses a bounded window,
  traffic selects arbitrary indices and the LRU application already has a
  custom table. Revisit E5 with a consumer that needs the same semantics.
  No production collection layout changed.

All 46 allocation tests passed. The review also passed in release mode.
Clippy and formatting passed. Normal CI runs each case at size eight
with 32 operations. Reproduce the larger sample with the last command.

```sh
cargo test --locked -p memobits-cli --test alloc_layer
cargo clippy --locked -p memobits-cli --test alloc_layer
cargo fmt --all -- --check
MEMOBITS_REVIEW=1 CARGO_BUILD_JOBS=1 CARGO_PROFILE_RELEASE_CODEGEN_UNITS=32 cargo test --locked --release -p memobits-cli --test alloc_layer collection_scaling -- --nocapture
```

### E1.4 Memory stability

2026-12-16, baseline `76af9a6` ([E1.3 CI](https://github.com/mhmtsnmzkanly/memobits/actions/runs/49764902871)).
The [FW-07 archive](https://github.com/mhmtsnmzkanly/memobits/blob/3075746b784a9487d20a2a5f18ef4608f27e9f04/docs/compiler/architecture-modernization/progress-through-2026-12-14.md#fw-07--stress-test-findings-batch-2026-12-08)
lists no outstanding LE900 or TE018 memory reproducer. The five original
ownership families (owned String fields, derived errors, optional Box
chains, forwarded shared Lists and destructured records) still pass the
[capped suite](../../../crates/memobits-cli/tests/fw07_memory_stability.rs).
Its retained-allocation control still traps. FW-04b subsequently addressed
dynamic-index swaps and F08, verified again in the swap suite. The archive's
callback and root import design questions are separate from heap stability.
Scoped callbacks are now exercised by KeyMap and root imports remain a
[documented restriction](../../language/known-limits.md).

The [same-instance test](../../../crates/memobits-wasm/src/tests.rs)
walks each allocated block header and removes blocks reachable from the
size classes and large-block free list. Inspection globals exist only in
observed unit-test modules. The test checks an early return with a heap
String in a List, refused overflow with a preserved element, and a large
reservation that succeeds only with growth. Each of three warmup rounds
and 256 measured rounds calls all three paths on the same Wasmi instance.

| Heap policy | Initial pages | Warm pages | Retained free blocks | Live blocks after each return |
| --- | ---: | ---: | ---: | ---: |
| Fixed, one heap page | 18 | 18 | 3 | 0 |
| Growable | 17 | 19 | 4 | 0 |

Page counts include stack and static data. No leak reproduced in these
cases. The block inspection covers this workload and allocator layout.
It does not establish a bound for arbitrary user programs.

Linux verification with two jobs and test threads passed 35 memory,
6 allocator, 7 swap and 214 Wasm tests, plus formatting and Clippy.

```sh
cargo test --locked -p memobits-cli --test fw07_memory_stability --test bk1_allocator
cargo test --locked -p memobits-cli --test r1_replace_swap
cargo test --locked -p memobits-wasm --lib repeated_calls_release -- --nocapture
cargo test --locked -p memobits-wasm --no-fail-fast
cargo fmt --all -- --check
cargo clippy --locked -p memobits-wasm --all-targets
```

### E1.3 Ownership cost

2026-12-16, baseline `17376ae` ([E1.2 CI](https://github.com/mhmtsnmzkanly/memobits/actions/runs/49756336239)).
The combined gate now validates once. Both independent workers still run
on valid IR, even after a move error. Standalone checks preserve their own
malformed-input diagnostics. After convergence, replay retains the computed
next state and skips all metadata writes. The fixed-point algorithm and
the order of diagnostics are unchanged.

The [probe](../../../crates/memobits-analysis/examples/ownership_cost.rs)
alternates standalone loan checking and combined ownership on a lowered
application. Three warmups precede twelve samples. Each column adds one
change to the previous version. Values are median combined times in ms.
The intermediate builds isolate state reuse and skipping discarded metadata
writes before removing duplicate structural checks.

| Application | Baseline | Reuse state | Read-only replay | Validate once |
| --- | ---: | ---: | ---: | ---: |
| basics | 0.300 | 0.279 | 0.251 | 0.208 |
| guide | 4.181 | 3.946 | 3.740 | 3.201 |
| mini-games | 383.711 | 433.622 | 391.719 | 346.845 |

For end-to-end builds the release CLI used no default features. Alternate
baseline and candidate order on each trial, time the entire build and
capture peak RSS with GNU time. All paired Wasm artifacts were byte-identical.
The table shows median and maximum of twelve runs after three warmups.
The host was shared. Outliers and small differences should be remeasured
on an idle host. Peak memory did not consistently improve.

| Application | Baseline ms | Candidate ms | Baseline KiB | Candidate KiB |
| --- | ---: | ---: | ---: | ---: |
| basics | 3.74 / 4.55 | 3.78 / 4.90 | 10368 / 10496 | 10624 / 10752 |
| guide | 20.99 / 197.80 | 19.15 / 151.66 | 13186 / 13440 | 13440 / 13572 |
| mini-games | 753.93 / 1155.52 | 622.48 / 912.12 | 28152 / 28364 | 27568 / 28440 |

A second mini-games trial rotated four release binaries through all four
positions at nice level 10. Median child CPU seconds (user plus system)
for the entire probe, including lowering, warmups and both checks, were
11.839, 10.771, 9.767 and 9.646 in implementation order. The isolated
reuse wall time above regressed on this shared host. CPU time supports
retaining reuse in the combined change. All 65 ownership tests passed,
as did formatting and Clippy.

The loan suite compared the complete ordered diagnostics of the combined
and standalone paths. A temporary print of the debug representations on
baseline and candidate produced identical output for 24 invocations on
the same fixtures, including invalid IR, overlaps and loop re-entry.

```sh
cargo run --locked --release -p memobits-analysis --example ownership_cost -- examples/topics/basics examples/guide examples/apps/mini-games
cargo build --locked --release --no-default-features -p memobits-cli
/usr/bin/time -f %M target/release/mb build --project examples/apps/mini-games/project.toml --output target/mini.wasm
cargo test --locked --release -p memobits-ownership --test loans -- --nocapture --test-threads=1
cargo test --locked -p memobits-ownership --no-fail-fast
cargo fmt --all -- --check
cargo clippy --locked -p memobits-ownership -p memobits-analysis --all-targets
```

### E1.2 Record tuple transport

2026-12-16, baseline `3d83aeb`. A4 now covers internal calls, returns
and whole-value patterns for tuples whose only heap storage belongs to
admitted records. The [shared model](../../../crates/memobits-ir/src/owner_model.rs)
tests each owner independently. IR checks inline cycles before transport.
The old record-only fixture failed with TE017 before the change. Review
identified a cycle through a nominal edge and an unsupported sibling case.
The [analysis tests](../../../crates/memobits-analysis/tests/destructure.rs)
now cover both, including rejection by Wasm compilation. Projected moves
and by-value transport of a nominal wrapper around a tuple remain gated.

The [fixed-page fixture](../../../crates/memobits-cli/tests/fixtures/tuple_owned_temporaries/record_scalar_pair.mb)
retries an insertion after refused growth, then exercises replacement,
take, discard, repeated fields, nested patterns and early exits 4,096
times from source and Wasm. The guide passed 349 tests from source and
standalone Wasm. All four documented execution modes returned 42.

Local Linux verification used two build jobs, two test threads, no debug
info and incremental compilation off. The workspace run exposed three
obsolete rejection expectations in one D2 test. They now exercise successful
execution. The D2 rerun passed all three tests. Full CI covers the default
and light builds and smoke checks on the resulting revision.

```sh
cargo test --locked -p memobits-analysis --test destructure
cargo test --locked -p memobits-cli --test tuple_owned_temporaries
cargo test --locked --workspace --no-fail-fast
cargo test --locked -p memobits-cli --test d2_owner_placement
cargo clippy --locked --workspace --all-targets
cargo fmt --all -- --check
```

### E1.1 Temporary List reads

2026-12-16, baseline `3e9b5e4`. The [E1 plan](roadmap-e.md) starts with
the remaining A3 receiver cases. Before the fix, the extended source/Wasm
fixture and early-return test failed with TE017. Discarding a block ending
in a List call failed IR validation with TE018. Scalar reads now allow
block and indirect call receivers without widening iteration, borrowing
or owned argument rules. Lowering moves fresh block-tail calls into a
temporary before block cleanup and registers it for release. Named tails
keep their existing storage. The IR validator is unchanged.

The [fixture](../../../crates/memobits-cli/tests/fixtures/cli/collections/temporary_reads.mb)
checks call counts and reuse of a named List. Two [memory tests](../../../crates/memobits-cli/tests/fw07_memory_stability.rs)
repeat discard and early index exit 2,048 times under a cap. Existing
negative cases cover escaping loans, writes to temporary places and
moves out of named owners. Review caught missing cleanup registration
and a possible move of a named tail. Both paths have regression coverage.

Local checks used two jobs and two test threads with incremental builds
and debug info disabled. The CLI, F04 and memory suites passed 383, 25
and 35 tests. The [guide](../../../examples/guide/README.md) passed 348
tests from source and standalone Wasm. Source, Wasmi, Wasmtime and
Component execution returned 42.
The compiler suites passed 495 tests. All six documented example checks
and eight formatter tests passed. Clippy and formatting checks passed.

```sh
cargo test --locked -p memobits-cli --test cli --test fw07_memory_stability --test f04_temporary_fields --no-fail-fast
cargo test --locked -p memobits-cli --test cli --test f04_temporary_fields --test fw07_memory_stability --test examples_documented --test s5_fmt --no-fail-fast
cargo test --locked -p memobits-analysis -p memobits-ir -p memobits-ownership --no-fail-fast
cargo clippy --locked -p memobits-analysis --all-targets
cargo fmt --all -- --check
```

### Rust Core collections and byte operations

2026-12-16, baseline `e53bc2a`. The previous package move still embedded
Memobits source. The [Rust catalog](../../../crates/memobits-core/src/library/mod.rs)
now builds all thirteen public types and interfaces on demand. The
[adapter](../../../crates/memobits-syntax/src/core_library.rs) supplies
locations and generic declarations without parsing source. The existing
type, ownership, specialization and Wasm passes handle the resulting calls.
No guest import, allocator policy or language rule changed. Scans remain
linear and queue removal still shifts subsequent elements.

The old manifests and code are frozen CLI test inputs. The
[API comparison](../../../crates/memobits-resolve/tests/core_api.rs)
checks nominal layouts, parameters, bounds, receiver modes and return types
against those fixtures. The [allocation tests](../../../crates/memobits-cli/tests/alloc_layer.rs)
exercise both implementations under fixed and growable limits, including
empty and duplicate retries and callback restrictions. The
[guide](../../../examples/guide/src/core_collections.mb) passes an owned
queue element to a cursor and checks a failed read before a successful read.

Local Linux verification used two build jobs, two test threads, disabled
incremental compilation and no debug info. Commands from the repository root

```sh
cargo test --locked -p memobits-core -p memobits-resolve -p memobits-analysis -p memobits-syntax --no-fail-fast
cargo test --locked -p memobits-cli --test alloc_layer --test byte_io --no-fail-fast
cargo test --locked -p memobits-cli --test examples_documented --test s5_fmt --no-fail-fast
cargo clippy --locked -p memobits-core -p memobits-syntax -p memobits-resolve -p memobits-analysis -p memobits-cli --all-targets
cargo package --offline --allow-dirty -p memobits-core
cargo build --locked -p memobits-cli
python3 -B docs/compiler/architecture-modernization/compare_maps.py target/debug/mb
```

All 595 compiler tests passed. The CLI suites passed 45 allocation tests,
7 byte I/O tests, 6 documented example checks and 8 formatter tests. The
[guide commands](../../../examples/guide/README.md) passed 347 tests both
from source and standalone Wasm. Source, Wasmi, Wasmtime and Component
runs returned `Ok(i32(42))`. All eight map comparisons returned the expected
hit count. The packaged crate built independently with 25 files and no
`.mb` sources. Clippy and `cargo fmt --all -- --check` passed.

### Core package location

2026-12-15, baseline `6586635`. All 13 public names are available through
Core. The [collections](../../../crates/memobits-core/collections.md)
and [byte helpers](../../../crates/memobits-core/byte-io.md)
were moved into the Core crate at that revision. The Rust implementation
above supersedes this step. The historical package commands below now refer
to the compatibility fixtures.

Local verification with the default CLI passed all 60 tests in
`cargo test --locked -p memobits-cli --test alloc_layer --test byte_io --test s5_fmt --no-fail-fast`.
Both source packages passed formatting and project analysis. The guide
passed 346 tests from source and standalone Wasm. Its source, Wasmi,
Wasmtime and Component runs returned `Ok(i32(42))`. A copy of the guide
from `d3bab4d` with just the two package paths updated passed all 345 tests.
[The map comparison](compare_maps.py) ran all eight cases. An offline
`cargo package --allow-dirty -p memobits-core` built the extracted crate
with both packages inside it.

### Compiler architecture research

2026-12-15, baseline `1c95e0b`. The [study](compiler-options.md) and
[raw timing samples](compiler-probes.md) cover the current editor path,
IR validation and ownership checks. Two isolated replay variants passed
65 ownership tests each. Both were evaluated in debug and release builds.
The production compiler remains unchanged by this study. The roadmap
research list links the proposals for review.

### Embedded source libraries

2026-12-15, baseline `d3bab4d` after the [examples CI](https://github.com/mhmtsnmzkanly/memobits/actions/runs/49661557861).
The owner requested promotion of mature library APIs. The previous catalog
supplied all eleven public collection names and both byte types from the same
tested sources. The five existing collection names, the custom-key group and
byte ranges loaded independently. The [guide](../../../examples/guide/project.toml)
now has no dependencies. Explicit imports retain their package identity.

Astra's review identified inference across module boundaries, interface and
alias conformance, shadowed parameters, associated types and collisions with
module or dependency names. [Resolver tests](../../../crates/memobits-resolve/tests/roots.rs)
and [CLI tests](../../../crates/memobits-cli/tests/byte_io.rs) exercise these
cases. The fixed-pool tests run the same refused insertion and ownership
recovery through both Core and explicit packages.

Local Linux verification used rustc and Cargo 1.99.0, two jobs, default
features, incremental compilation disabled and debug info disabled.

```sh
cargo test --locked -p memobits-core -p memobits-resolve -p memobits-analysis --no-fail-fast
cargo test --locked -p memobits-cli --test byte_io --test alloc_layer --test examples_documented --no-fail-fast
mb analyze-project --project crates/memobits-cli/tests/fixtures/legacy-core/collections/project.toml --lib
mb analyze-project --project crates/memobits-cli/tests/fixtures/legacy-core/byte_io/project.toml --lib
mb test --project examples/guide/project.toml
```

The three compiler crates passed 423 tests. The focused CLI suites passed
45 allocation, seven byte I/O and six documented example checks.
`cargo fmt --all -- --check` and `cargo clippy --locked -p memobits-core -p memobits-resolve -p memobits-analysis -p memobits-cli --all-targets` passed.
The [guide commands](../../../examples/guide/README.md) passed 346 tests
from source and the test Wasm. Source, Wasmi, Wasmtime and Component runs
returned `Ok(i32(42))`. The ordinary artifact remained 3,767 bytes.

Source analysis accepts both packages. Checking them as binary libraries
with `mb check --lib` reports PE006 because the binary ABI does not represent
their interfaces and generic types. This change does not extend the ABI.

### D5 Final review

2026-12-15. The [WP-09 report](final-report.md) compares `4db2049`
with the last code revision `846965b`.
[Full and Release CI](https://github.com/mhmtsnmzkanly/memobits/actions/runs/49634573799)
passed on Linux, macOS and Windows. Each platform uploaded both CLI and
runner builds. [Fast CI](https://github.com/mhmtsnmzkanly/memobits/actions/runs/49635764145)
also passed on documentation revision `1a1e900`. The changes following
`846965b` are documentation and measurement data only.

Astra 6.3 High reviewed the architecture, checked the seven CSV files
and reproduced the duplication, timing, memory and binary size figures.
The optimized Rust CLI rebuild median rose 11.7%. The pinned debug
rebuild median was unchanged. The [setup investigation](final-report.md#direct-main-comparison)
isolates the Wasmi timing difference. Main now includes this work at
`a6b0400`. [Full CI](https://github.com/mhmtsnmzkanly/memobits/actions/runs/49649958148)
passed on all three platforms.

### D5 Documentation checks

2026-12-15, code `846965b`. [Fast CI](https://github.com/mhmtsnmzkanly/memobits/actions/runs/49634575555)
passed. Astra 6.3 High found ten example pipelines where the grant
went to `printf` or its input. Replayed all ten after moving the grant
to the runner, substituting `target/release/mb` for the Cargo launcher.
All exited successfully. [MiniSQL](../../../examples/apps/minisql/README.md)
selected just the row for ID 1. The [agent example](../../../examples/apps/rl-tool-agent/README.md)
ran from source and a fresh artifact. Checked the allocation policy name,
headerless CLI fallback, Core host limits and smoke binary names against
the implementation.

### D5 Review instrumentation

2026-12-15, baseline `2b9ccd7`. The [inventory tool](../tools/review.py)
compared tracked Rust sources and direct path dependencies at `4db2049`,
`f2182ca` and `783f841`. The [map test](verification.md#repeated-map-measurements)
now records instruction count, CLI checks and per-engine fuel. Astra 6.3
High checked the inventory against Git and reviewed the test harness.
`MEMOBITS_REVIEW=1 cargo test --locked -p memobits-cli --no-default-features --test alloc_layer repeated_map_replacements -- --nocapture`
passed one measurement test in a separate build of the candidate.
The [architecture walkthrough](../architecture.md#walkthrough-from-source-to-result)
ran with the updated manifest and startup grant. It returned 5 for text,
57911 for the Core example and 7 after printing 42 for the console example.

### D2 Common Core inventory

2026-12-15, baseline `783f841`. The [CORE-04 inventory](core-api-inventory.md) records existing operations,
consumer examples and the decisions needed before each family can grow.
It introduces no APIs. Astra 6.3 High reviewed the inventory and the two
gate decisions below independently of implementation.

### D3 Optimization gate

The [Phase 5 packages](work-packages.md#phase-5--verified-optimization-engine)
remain deferred. The [earlier DG-2 review](https://github.com/mhmtsnmzkanly/memobits/blob/3075746b784a9487d20a2a5f18ef4608f27e9f04/docs/compiler/architecture-modernization/progress-through-2026-12-14.md#dg-2--wp-09--final-architectural-review-2026-12-09)
requires an owner decision and a measured case. In the
[B13 experiment](progress.md#b13-step-8-collection-measurements) the
repeatable cost was parsing and checking source during compilation.
Narrowing the source inclusion boundary brought build medians within
the review threshold. The Wasmtime variation occurred on byte-identical
input. Neither result identifies a guest pass that would pay for a new
optimizer. The [EqMap crossover](core-and-collections.md#hashing-demand-decision) concerns the choice of data structure.

Reopen with a reproducible problem measured against the WP-01c baseline, a reference implementation, a target
metric and DG-2 approval. Start with WP-05a effects and an identity pipeline.
Require proof of trap order and resource behavior before WP-05b folding and
dead code, WP-05c inlining, WP-05d bounds checks or WP-05e copy, allocation
and tail-call changes. No pass or public switch is enabled by this review.

### D4 Physical library gate

The [Phase 6 packages](work-packages.md#wp-06a--physical-library-loader-and-trusted-intrinsic-contract)
remain deferred. The [Core and collection inventory](core-and-collections.md)
identifies one shared source for the built-in collections and the explicit
source package. The byte helpers already work as a regular source package.
The remaining specialized operations have compiler responsibilities such
as validating ownership, scalar widths and guest layout. The string method
collision in [D1](#d1-typed-dispatch) calls for using the existing typed selection in lowering.
Moving the declarations into a trusted library would leave that bug intact.

A new WP-01d finding must identify duplicated behavior or a dependency
constraint that requires physical sources. WP-06a additionally needs
DG-2 approval and verified WP-05c inlining. Without these prerequisites
the compiler keeps its existing namespaces and introduces no trusted
intrinsic declarations. Reassess WP-06b through WP-06d after WP-06a.

### D1 Typed dispatch

2026-12-15, baseline `96bc1a6`. The [guide regression](../../../examples/guide/src/generics.mb)
binds the result of a zero-argument extension named `concat`. Previously
the initializer assumed the string operation and indexed a missing
argument. It now checks `StrOp::Concat`. Temporary view handling likewise
uses the selected string method. Optional push and outcome predicates use
the validated Option and Result tag order. Host allocation checking reads
the typed result. Lowering converts primitive operators once and uses IR
operators for signed minima and short-circuit branches.

Initial lookup of source spellings, extension resolution, diagnostics and
constant expressions without typed facts still need source names. They
remain at their existing boundaries. Astra 6.3 High reviewed the typed
dispatch and confirmed that the original panic now returns 42.

The light builds of `f2182ca` and the revised compiler ran
[the equivalence script](../tools/equivalence.sh) sequentially with
`ROOT` set to the same extraction of `examples` and `libraries` from
`f2182ca`. All 2,048 files matched, including 124 Wasm hashes. Both
test-build failure lists were empty. All 62 projects passed syntax,
check, build, test, source and standalone runs and repeated test builds.
In single-file mode 54 inputs with imports failed analysis and ownership
identically. The new regression runs separately because it crashes the
old compiler.

```sh
cargo test --locked -p memobits-cli --test cli --test alloc_layer --test host_capability_cli --test check_cli --test list_builders --no-fail-fast
cargo build --locked -p memobits-cli -p memobits-runner
target/debug/mb fmt --check --project examples/guide/project.toml
```

478 tests passed across the five default targets. The earlier light
run of the same targets passed 417 tests before the final equivalent
view comparison. The [guide](../../../examples/guide/README.md) passed
345 tests from source and standalone Wasm. Source, both Core engines
and the Component returned `Ok(i32(42))`.

[C1 Fast CI](https://github.com/mhmtsnmzkanly/memobits/actions/runs/49633457120) passed on `96bc1a6`.

### C1 Editor services

2026-12-15, baseline `f2182ca`. A file has a canonical identity and a client
URI. Closing a removed workspace document clears diagnostics. Workspace
fallback uses the declared source directory even with missing dependencies.
Definition, references and completion qualify imports in the declaring
package. Grouped aliases retain independent source locations. Rename checks
the edited snapshot before returning edits and confines them to the selected
project. Syntax-based token positions use UTF-16 deltas.
See [scope and limitations](../../language/lsp.md) and the [stdio
regressions](../../../crates/memobits-cli/tests/lsp.rs).

Astra 6.3 High reviewed workspace identity, edit safety, token positions
and cancellation. After revisions, `cargo test --locked -p memobits-cli --test lsp --bin mb --no-default-features --no-fail-fast`
passed 52 binary tests and 18 integration tests. Formatting passed with
`cargo fmt --all -- --check`. The preceding B16 change passed
[Fast CI](https://github.com/mhmtsnmzkanly/memobits/actions/runs/49632649447).

### B16 Host selection and artifact execution

2026-12-15, baseline `1e1be04`. The [project contract](../../language/package-dependencies.md)
selects a host before resolving dependencies. Inline, external and declared
graphs retain the same source identity. Repeated manifests must agree on
placement and selection. A manifest alias may differ from the local symbol.
The [regressions](../../../crates/memobits-cli/tests/host_selection.rs) cover
two aliases, a shared nominal type across a diamond, direct extension
visibility, attempts to bypass selection, permission errors, stale sidecars
and publication. Memory stress tests that deliberately change Wasm limits
regenerate the locator using the same header and the new bytes.

**WP-08a.** [Text I/O](../../../examples/apps/text-io/README.md) consumes
console input and output. The [optional report](../../../examples/topics/optional-console/README.md)
handles denial before any output. The runner fixes grants at startup.
The standalone [runtime binary](../../../crates/memobits-runner/src/main.rs)
shares artifact loading and has no compiler dependency. The release
workflow packages both executables in default and lightweight modes.
No additional file, clock or network service has an accepted consumer.

**Earlier CI.** [Full CI at d47c405](https://github.com/mhmtsnmzkanly/memobits/actions/runs/49620167962)
passed Linux, Windows and macOS. Fast CI at 1e1be04 passed after
the earlier B15-only run was superseded. The B16 migration changes
artifact hashes and manifest syntax. Use a matching compiler and fixture
revision for measurements.

**Local checks.** On Linux x86-64 with Rust 1.99.0, the broad default run
passed 2346 tests with six failures. The lightweight run passed 1237 with
six failures. The remaining fixtures needed explicit grants, an updated
locator for a deliberately invalid indirect call, the internal permission
query signature or the unresolved import diagnostic. The affected targets were
rerun after the fixes. Astra 6.3 High reviewed startup permissions,
the command and runner paths, publication, aliases and the migration.

```sh
cargo fmt --all -- --check
cargo test --locked --workspace --no-fail-fast
cargo test --locked -p memobits-cli -p memobits-runner --no-default-features --no-fail-fast
cargo test --locked -p memobits-cli --test mini_games --test h1_function_values --no-fail-fast
cargo test --locked -p memobits-cli --test mini_games --test h1_function_values --no-fail-fast --no-default-features
cargo test --locked -p memobits-project -p memobits-resolve -p memobits-analysis --no-fail-fast
cargo test --locked -p memobits-cli --test host_selection --test fixed_memory_packages --test cli --test lsp --test host_capability_cli --test check_cli --test byte_io --no-fail-fast
cargo build --locked -p memobits-cli -p memobits-runner
bash .github/scripts/cli-smoke.sh debug default
cargo test --locked -p memobits-cli --no-default-features --test host_selection --test fixed_memory_packages --test cli --test lsp --test host_capability_cli --test check_cli --test byte_io --no-fail-fast
cargo build --locked -p memobits-cli -p memobits-runner --no-default-features
bash .github/scripts/cli-smoke.sh debug light
cargo clippy --locked --workspace --all-targets -- -D warnings
python3 -B docs/compiler/architecture-modernization/compare_maps.py target/debug/mb
```

All affected tests passed on rerun. The final targeted runs passed
435 project, resolver and analysis checks, 501 default CLI tests and
440 lightweight CLI tests. Clippy and both smoke scripts passed, including
344 guide tests per configuration. Source and standalone test artifacts
also passed 344 tests each. The two module engines and Wasmtime component
returned Ok(42). All eight map comparison scenarios returned 512.
The final broad rerun is delegated to Full CI.

### B16 Artifact codec

2026-12-15, baseline `163e249`. The owner chose the [postcard header
and JSON locator](../../language/artifact-header.md), separate ABI
sections, grants fixed at startup and source interfaces in `[exports]`.
CLI integration follows separately. Astra 6.3 High reviewed the codec.
Formatting, 38 tests and Clippy passed.

```sh
cargo fmt --all -- --check && cargo test --locked -p memobits-package-abi && cargo clippy --locked -p memobits-package-abi --all-targets -- -D warnings
```

### B15 Byte views and endian cursors

2026-12-15, baseline `c84e68d`. The [source package](../../../crates/memobits-core/byte-io.md)
uses private checked offsets and a fresh array loan per call. The
[guide](../../../examples/guide/src/byte_io_examples.mb) covers empty
and invalid ranges, ordered visits, unaligned access, byte order and
atomic refusal. The [negative checks](../../../crates/memobits-cli/tests/byte_io.rs)
cover private state, array length and aliasing. Astra 6.3 High reviewed
the view and cursor separately.

```sh
cargo test --locked -p memobits-cli --test byte_io --test list_builders --test alloc_layer --test check_cli --no-fail-fast
cargo build --locked -p memobits-cli
target/debug/mb fmt --check --project crates/memobits-cli/tests/fixtures/legacy-core/byte_io/project.toml
target/debug/mb check --project examples/guide/project.toml
target/debug/mb test --project examples/guide/project.toml byte_cursor
cargo clippy --locked -p memobits-cli --tests -- -D warnings
```

All 79 integration tests passed. The library formatter, project check,
two cursor tests and Clippy passed. The guide passed 344 tests from
source and standalone Wasm. Source, both module engines and the Wasmtime
component returned Ok(42). Fast CI passed at d47c405 and c84e68d.
Full CI run 49620167962 passed Linux at d47c405 with other systems pending.

### B14 List spread and comprehensions

2026-12-15, baseline `d47c405`. The [guide](../../../examples/guide/src/collections.mb)
exercises ordered spread and filtered comprehensions. Construction uses a
private List local and ordinary iteration. Expected element types flow to
insertions. A held loan prevents implicit transfer of a non-copy owner.
Stage propagated owners before insertion and stage array elements across
control-flow splits to avoid TE018 in nested initializers. The
[regressions](../../../crates/memobits-cli/tests/list_builders.rs)
cover early exits, invalid syntax, missing context, loans, nested owners
and repeated execution with one fixed page. Astra 6.3 High reviewed
spread, comprehension and array cleanup separately.

The default CLI suite passed 460 tests with
`cargo test --locked -p memobits-cli --test list_builders --test alloc_layer --test cli --test e1b_lists --test d2_nested_owner_transport --test d2_owner_placement --test tuple_nested_arrays --test labelled_loops --no-fail-fast`.
The syntax corpus then exposed trailing commas in expanded comprehension
layouts. Keep the closing bracket directly after the body, even when
comments force a line break. Astra 6.3 High checked the fix against the
parser. All 171 tests in
`cargo test --locked -p memobits-syntax --no-fail-fast` passed after
the change, including seven corpus tests.
`cargo fmt --all -- --check` and
`cargo clippy --locked --workspace --all-targets -- -D warnings` passed.
The nine List builder tests passed again. The [guide commands](../../../examples/guide/README.md)
passed all 340 source and standalone tests. Source, both core engines and
the Wasmtime Component returned `Ok(i32(42))`. The guide format check passed.

### B13 step 9 MEM-01 verification

2026-12-15, baseline `3aa81a7` plus the step 8 loader change and
measurement tests. The [acceptance matrix](core-and-collections.md#mem-01-acceptance-review)
maps the policy to executable checks. The [package suite](../../../crates/memobits-cli/tests/fixed_memory_packages.rs)
now inspects declared page limits and growth instructions for bundled and
sidecar libraries. The root of the external List example has no memory
section. The String echo root and library each have one fixed memory.
A mismatched explicit page count produces PE006 on both source paths.
The same settings run successfully. With automatic sizing, the sidecar may set a smaller independent
pool. Its trap contrasts with the same inline allocation using the
root estimate. Astra 6.3 High identified that boundary and a missing
estimate for constructor wrappers. Mark a capacity taken directly
from an immutable parameter in IR and size it at each direct call
with an integer literal or named constant. The [constructor test](../../../crates/memobits-cli/tests/alloc_layer.rs)
covers Queue, IntSet, two calls to a user helper, block headers and
an explicit one-page limit. Dynamic values, indirect calls and longer
forwarding chains have no such estimate. Local targeted checks passed 45
allocation tests and 27 package tests. The previous
[Fast CI run](https://github.com/mhmtsnmzkanly/memobits/actions/runs/49604307019)
passed.

[Full CI on the same revision](https://github.com/mhmtsnmzkanly/memobits/actions/runs/49604368067)
failed formatting checks on all three operating systems. Whitespace
perturbations split or detached adjacent question marks and the formatter
could drop a comma after a contextual record in a match arm. Preserve
operator adjacency in the shared test helper and distinguish record fields
from statement blocks. Astra 6.3 High reviewed both fixes. The release
corpus passed across 3,596 programs and five layouts, with a separate
regression covering both failures in one program.

The expanded debug corpus then exposed an additional grouping bug.
Comments can force a fallback such as `b ?? (w + n)` to wrap. The
formatter treated the parentheses as call arguments and inserted a
comma, changing the fallback to a one-element tuple. Use the parsed
operator marker when classifying the opening parenthesis. The regression
checks 54 placements of block and line comments for tree preservation
and idempotence.

Local verification used two build jobs, two test threads and disabled
incremental compilation and debug symbols. The initial
`cargo test --locked --workspace --no-fail-fast` passed 2,312 tests and
failed one comment-layout case. After fixing that case, all 170 tests
in `cargo test --locked -p memobits-syntax --no-fail-fast` passed,
including six corpus tests. The following checks also passed.

- `cargo fmt --all -- --check`, `cargo check --locked --workspace`
  and `cargo clippy --locked --workspace --all-targets -- -D warnings`.
- `cargo test --locked -p memobits-cli --test fixed_memory_packages --test alloc_layer --no-fail-fast`
  and `cargo test --locked -p memobits-cli --no-default-features --no-fail-fast`
  (72 targeted default tests and 1,215 light CLI tests).
- `mb fmt --check --project crates/memobits-cli/tests/fixtures/legacy-core/collections/project.toml` and the
  [guide commands](../../../examples/guide/README.md). The guide passed
  all 338 tests from source and from emitted Wasm. Source, core Wasm
  on both engines and the Wasmtime Component returned `Ok(i32(42))`.

- `bash .github/scripts/cli-smoke.sh debug default` and
  `bash .github/scripts/cli-smoke.sh debug light` passed.
  Keep the seven generic artifact paths in their individual test directories
  to prevent concurrent compiler runs from replacing each other's output.
  `cargo test --locked -p memobits-cli --test cli generic_` passed all 28 matches.

### B13 step 8 collection measurements

2026-12-15. Run the historical commands below at `d47c405`, before the host manifest migration. Compare `0e797dc` (before the B13 changes on this branch)
and `3aa81a7`, then repeat with the Core source boundary in this change. The [harness](../../../crates/memobits-cli/tests/alloc_layer/measurement.rs)
uses one project path for both compilers. The [513-byte input](../../../crates/memobits-cli/tests/fixtures/alloc_layer/map_reuse.mb)
has SHA-256 `ce7d1869cc601f53f7277a74b8613ff51bf36da4a65c3ef481da0591791fd80c`.
It inserts 32 owned strings, replaces them 256 times, requests a
131072-byte List reservation and removes the last key twice to check
the surviving map. The result is 1 on refusal and 2 on success.
Each call creates fresh collections in the same guest instance.

Ubuntu 24.04.5 x86-64, Linux 6.8.0-155-generic, AMD Ryzen 9 9950X,
four virtual CPUs, Rust 1.99.0, default features, release profile,
Wasmi 2.0.0 and Wasmtime 38.0.4. Both engines use their default
configurations without fuel metering. The guest stack is 10240 bytes.
Fixed mode requests one heap page. The host caps guest linear memory
at the module's initial size or four pages above it. Capture setup
separately from repeated calls. Each timed series discards three warmups
and records ten samples. The build series includes CLI startup and file
I/O. The test checks reproducibility and compares both Core and Component
bytes with trap locations stripped. For the scalar entry, only the test execution copy gains a memory export.
The wrapper preserves the original instruction streams. Host build RSS and guest linear
memory are different measures. Retained page counts include stack and
reserved space. The fixture does not expose peak live allocator bytes.

```sh
work=$(mktemp -d)
git worktree add --detach "$work/baseline" 0e797dc
export CARGO_TARGET_DIR="$work/target" CARGO_BUILD_JOBS=2 CARGO_INCREMENTAL=0
export CARGO_PROFILE_RELEASE_CODEGEN_UNITS=32
(cd "$work/baseline" && /usr/bin/time -v nice -n 15 cargo build --release --locked -p memobits-cli)
cp "$work/target/release/mb" "$work/baseline-mb"
cargo clean --release -p memobits-analysis -p memobits-wasm -p memobits-ir -p memobits-resolve -p memobits-cli
/usr/bin/time -v nice -n 15 cargo build --release --locked -p memobits-cli
for trial in 1 2 3 4 5; do
    MEMOBITS_BASELINE_CLI="$work/baseline-mb" taskset -c 2 nice -n 15 cargo test --release --locked -p memobits-cli --test alloc_layer repeated_map_replacements -- --nocapture
done
cargo clean
unset CARGO_TARGET_DIR CARGO_PROFILE_RELEASE_CODEGEN_UNITS
git worktree remove "$work/baseline"
unlink "$work/baseline-mb"
rmdir "$work"
```

The clean baseline CLI build took 326.35 s with 1,310,084 KiB peak RSS.
Building `3aa81a7` after reusing dependencies took 60.60 s and 466,052 KiB.
Those costs are not comparable because the second build reused dependencies.
Run the script above from the revision containing the step 8 change to
reproduce the revised series. For the original series use
the same test files with the compiler and collection library at `3aa81a7`.
For the control point `MEMOBITS_BASELINE_CLI` at the revised compiler too.
The revised and control series invoked the built release test executable
directly with the same filter and flags. Timed subprocesses ran on CPU 2.

[Raw samples and setup times](collection-timings.csv) include five trials
per series, 50 timed calls per cell. In the original series median build
time increased 18.3% fixed and 15.0% growable. Core was parsing and
checking declarations that only explicit source consumers could use.
The [loader](../../../crates/memobits-resolve/src/loader.rs) now uses
the prefix ending before the package-only interfaces. Explicit dependencies
still parse the entire file. The revised series follows. Values are
medians with minimum and maximum in parentheses, in microseconds.

| Work | Baseline | Revised |
| --- | --- | --- |
| Fixed build | 17320 (16403–40879) | 16974 (15545–62577) |
| Growable build | 17797 (16182–51372) | 17122 (15889–38044) |
| Fixed Wasmi | 211.4 (203.2–861.2) | 213.5 (204.3–289.3) |
| Fixed Wasmtime | 35.8 (33.7–85.7) | 38.4 (33.8–57.1) |
| Refusal Wasmi | 210.5 (202.2–353.7) | 212.7 (206.2–318.6) |
| Refusal Wasmtime | 36.4 (33.7–45.0) | 37.4 (33.9–49.6) |
| Growth Wasmi | 211.4 (203.2–239.2) | 207.7 (203.6–241.5) |
| Growth Wasmtime | 37.5 (33.9–58.5) | 36.1 (34.1–49.1) |

Build medians returned to within 5% of baseline. The fixed Wasmtime
median rose 7.0% despite byte-identical inputs and the same host
executable. The control using the revised CLI for both positions
also showed a 4.2% increase in the second position and individual
trial medians from 33.8 to 63.9 microseconds. The shared host and
fresh JIT setup limit timing precision. No guest speed claim.

All three series verified zero Core imports, 11 defined functions and
identical stripped bytes across each pair. Fixed Core and Component
sizes were 5602 and 5658 bytes, with two initial and maximum pages,
no growth instruction and two pages retained. Growable sizes were
5630 and 5686 bytes, with a growth instruction, one initial page and
a declared maximum of 65535. A one-page host cap forced refusal, with
one page retained. A five-page cap enabled success, with three pages
retained. Neither engine needed more pages after the first call.

### B13 steps 6 and 7 ordered visits

2026-12-15, baseline `948000b`. Preserve array and List loops, including
temporary owner cleanup on break and return. Add [visitors](../../../crates/memobits-core/collections.md#visiting-entries-in-order)
for all eleven queue, set and map variants. A visitor may update independent
captures. It borrows each item or key/value pair until callback return.
A false result stops traversal. Reserve and shrink preserve insertion
order, duplicates retain their position, and reinsertion appends.
The Wasm validator recognizes a scoped callback loaded from a borrowed
function parameter. It keeps the single-use projection and named-root
checks. This also fixes the step 4 LE900 for record values containing
owned text. The [fixed-page regression](../../../crates/memobits-cli/tests/alloc_layer.rs)
exercises early stop 4096 times and replaces a field through the writer.
Astra 6.3 High independently checked both iteration and ordering. The
ordering review prompted a fourth entry to distinguish shifting from
swap removal, signed keys and order-sensitive checks for each variant.
The step 4 [Fast CI run](https://github.com/mhmtsnmzkanly/memobits/actions/runs/49602222876)
passed.

Linux, Rust 1.99.0, B1 settings. 535 CLI and 213 Wasm tests passed, none
ignored. The focused rerun covered the final order and field replacement
assertions. Formatting and Clippy passed. The [guide](../../../examples/guide/README.md)
passed 338 tests from source and standalone test Wasm. Source, Wasmi,
Wasmtime and Component returned `Ok(i32(42))`. The collection filter
passed 59 tests. The LRU example passed 14 tests.

```sh
cargo fmt --all -- --check
cargo test --locked -p memobits-cli --test alloc_layer --test scoped_share --test h1_function_values --test h2_closures --test h5_owned_closures --test h5b_function_ownership --test cli --test e1b_lists --test f04_temporary_fields --no-fail-fast
cargo test --locked -p memobits-wasm
cargo clippy --locked -p memobits-wasm --all-targets -- -D warnings
cargo clippy --locked -p memobits-cli --test alloc_layer -- -D warnings
cargo build --locked -j2 -p memobits-cli
target/debug/mb fmt --check --project crates/memobits-cli/tests/fixtures/legacy-core/collections/project.toml
target/debug/mb test --project examples/guide/project.toml collections:: | tail -1
target/debug/mb test --project examples/apps/lru-cache/project.toml | tail -1
cargo test --locked -p memobits-cli --test alloc_layer collection_visits
target/debug/mb test --project examples/guide/project.toml collection_visits
```

### B13 step 5 hashing demand

2026-12-15, step 4 tree committed as `948000b`. The
[demand review](core-and-collections.md#hashing-demand-decision) leaves
hashing conditional. Reproduce the consumer inventory with

```sh
git grep -lE '(KeyMap|KeySet|IntSet|IntMap|EqMap|EqSet|Map<|Set<)' 948000b -- '*.mb'
```

For a synthetic scan, use the B1 settings and debug CLI on Linux.
Build with `cargo build --locked -p memobits-cli`. In a temporary project
with package name `linear`, entry `main::main`, `alloc=false` and
`fixed_heap_pages=1`, substitute each decimal size for `SIZE` in
`src/main.mb`.

```mb
fn main() -> i32 {
    var keys: IntSet = IntSet::with_capacity(SIZE);
    loop i in 0..SIZE { assert(keys.insert(i as u32)); }
    var hits: i32 = 0;
    loop i in 0..512 {
        if keys.contains(SIZE - 1) { hits += 1; }
        if keys.contains(SIZE) { hits += 1; }
    }
    hits
}
```

Run `mb build --strip --output set.wasm` then `mb run set.wasm` six
times with Wasmi. Discard one warm-up. Measure each subprocess with
Python `time.perf_counter()`, including startup and Wasm loading. All
returned `i32(512)`. The shared host introduces noise. These measurements
include population and 512 last-key hits alternating with 512 misses.

| Keys | Wasm bytes | Five runs (ms) | Median (ms) |
| --- | --- | --- | --- |
| 2 | 3017 | 4.41, 4.57, 3.24, 3.22, 5.90 | 4.41 |
| 8 | 3017 | 4.30, 3.87, 4.00, 3.54, 15.11 | 4.00 |
| 64 | 3021 | 6.62, 5.62, 5.50, 21.00, 6.22 | 6.22 |
| 256 | 3021 | 14.52, 15.21, 30.26, 14.48, 14.39 | 14.52 |

On the step 6 working tree, run the [comparison](compare_maps.py)
with `python3 -B docs/compiler/architecture-modernization/compare_maps.py target/debug/mb`.
It repeats the same measurement procedure for the LRU example's
`Key64` and `i32` values in both maps. Each starts empty. The chained
table starts with four buckets. The comparator uses all 64 bits in
each case. The fixture exercises membership alone after insertion.
Astra 6.3 High reproduced both comparisons and the same Wasm sizes.
Run-to-run noise includes CLI startup. These are sample medians,
not performance guarantees.

| Keys | EqMap bytes | Chained bytes | EqMap median ms | Chained median ms |
| --- | --- | --- | --- | --- |
| 5 | 3398 | 8877 | 3.06 | 3.55 |
| 8 | 3398 | 8877 | 3.75 | 3.15 |
| 64 | 3401 | 8880 | 8.56 | 4.30 |
| 256 | 3401 | 8880 | 25.54 | 3.71 |

### B13 step 4 general equality

2026-12-15, baseline `fcfb69d`. Add `KeyEquality`, `EqSet` and `EqMap` to
the explicit [source package](../../../crates/memobits-core/collections.md).
Use an associated type for the second borrowed operand. The implementer
guarantees stable equivalence. Preserve the separate ID path. Check
unequal high bits, equal representations, original key retention,
`PartialEq` alone, a mismatched operand, duplicate cleanup and refusal
with two owned values. Astra 6.3 High also checked coexisting ID and
equality implementations. Both map families retain LE900 for a callback
borrowing a projected record value with a String field. Revisit indirect
callback validation for iteration in step 6. Reserve before building the new pair to support
an owned String value. The previous [Fast CI run](https://github.com/mhmtsnmzkanly/memobits/actions/runs/49600811371)
passed.

Linux, Rust 1.99.0, B1 settings. All 40 allocation tests passed, including
the three equality tests. The collection filter passed 54 guide tests.
Formatting and Clippy passed. The [guide](../../../examples/guide/README.md)
passed 333 tests from source and standalone test Wasm. Source, Wasmi,
Wasmtime and Component returned `Ok(i32(42))`.

```sh
cargo fmt --all -- --check
cargo test --locked -j2 -p memobits-cli --test alloc_layer
cargo clippy --locked -p memobits-cli --test alloc_layer -- -D warnings
cargo build --locked -j2 -p memobits-cli
target/debug/mb fmt --check --project crates/memobits-cli/tests/fixtures/legacy-core/collections/project.toml
target/debug/mb test --project examples/guide/project.toml collections:: | tail -1
cargo test --locked -p memobits-cli --test alloc_layer equality_keys
```

### B13 step 2 scoped mutation

2026-12-15, baseline `0e797dc`. Implement `KeyMap.update` with a scoped
writer. Allow exclusive loans of primitive projections of named mutable
owners for immediate share arguments. Preserve the checks on stored
handles and overlapping access. Reject borrowed receivers of share
methods, escaping callback loans and unsupported Unit optionals before
IR validation. Validate a closure's writes through declared parameters
at the call and its captured writers at closure creation. Astra 6.3 High
checked all twelve primitive types, captures, aliasing, early returns,
invalid results and 4096-iteration one-page reuse. See the
[projection tests](../../../crates/memobits-cli/tests/scoped_share.rs)
and [collection tests](../../../crates/memobits-cli/tests/alloc_layer.rs).
The B12 [Fast CI run](https://github.com/mhmtsnmzkanly/memobits/actions/runs/49598538734) passed.

Linux, Rust 1.99.0, B1 settings. All 154 CLI, 41 analysis and 133 IR and
ownership tests passed, none ignored. The focused filters reran three
CLI tests and five guide tests. Formatting and Clippy passed. The
[guide](../../../examples/guide/README.md) passed 332 tests from source and
standalone test Wasm. Source, Wasmi, Wasmtime and Component returned
`Ok(i32(42))`. The full MEM-01 checks remain separate.

```sh
cargo fmt --all -- --check
cargo build --locked -j2 -p memobits-cli
target/debug/mb test --project examples/guide/project.toml key_map_
target/debug/mb fmt --check --project crates/memobits-cli/tests/fixtures/legacy-core/collections/project.toml
cargo test --locked -j2 -p memobits-cli --test alloc_layer key_map_
cargo test --locked -p memobits-cli --test scoped_share --test alloc_layer --test f04_temporary_fields --test multiple_assignment --test wp20_s_gaps --test h1_function_values --test h2_closures --test h5_owned_closures --test h5b_function_ownership --no-fail-fast
cargo test --locked -p memobits-analysis --test array_results --test array_calls --test structs
cargo test --locked -p memobits-ownership -p memobits-ir
cargo clippy --locked -p memobits-analysis -p memobits-ir --all-targets -- -D warnings
```

### B12 contextual record literals

2026-12-15, baseline `9985e5a`. A leading field name and colon distinguish
a record from a block, including a block tail or a match arm. Keep empty
blocks and inferred structural types. A concrete expected nominal struct
selects its own field checks and default helpers. Retain generated calls
through lowering so each specialization keeps its expression identities.
The [CLI tests](../../../crates/memobits-cli/tests/contextual_records.rs)
cover control flow, aliasing, visibility, defaults and evaluation order.
Astra 6.3 High verified these cases and six one-page 8192-iteration runs.
The B11 [Fast CI run](https://github.com/mhmtsnmzkanly/memobits/actions/runs/49597146811) passed.

Linux, Rust 1.99.0, B1 settings. All 43 CLI, 21 analysis, 98 syntax and
50 resolver tests passed, none ignored. Formatting and Clippy passed.
The [guide](../../../examples/guide/README.md) passed 330 tests from
source and standalone test Wasm. Source, Wasmi, Wasmtime and Component
returned `Ok(i32(42))`.

```sh
cargo fmt --all -- --check
cargo test --locked -p memobits-cli --test contextual_records --test d1_anonymous_shapes --test d2_record_owner_transport --test field_defaults --test bodyless_values --test lsp --no-fail-fast
cargo test --locked -p memobits-analysis --test anonymous_shapes --test structs
cargo test --locked -p memobits-syntax --test d1_anonymous_forms --test parser --test format_cases
cargo test --locked -p memobits-resolve
cargo clippy --locked -p memobits-analysis -p memobits-resolve -p memobits-syntax --all-targets -- -D warnings
```

### B11 interpolation expressions

2026-12-15, baseline `6e7e76b`. Parse single-line expressions inside
placeholders with the original source offsets and nesting limit. Run
normal resolution and constant checks. Capture scalars and borrow String
places in order. Stage propagated Strings for immediate reads. Fix TE018
when extracting an owning optional field, including a flattened optional
with heap-owning siblings. Astra 6.3 High verified the fixes and ran 21
one-page tests with 8192 iterations each. Bind expressions containing
braces or quoted strings before interpolation. See the
[regression tests](../../../crates/memobits-cli/tests/g4_interpolation.rs).
The B10 [Fast CI run](https://github.com/mhmtsnmzkanly/memobits/actions/runs/49594629486) passed.

Linux, Rust 1.99.0, B1 settings. All 116 syntax, 89 CLI and 21 analysis
tests passed, none ignored. Formatting and Clippy passed. The
[guide](../../../examples/guide/README.md) passed 329 tests from source
and standalone test Wasm. Source, Wasmi, Wasmtime and Component returned
`Ok(i32(42))`.

```sh
cargo fmt --all -- --check
cargo test --locked -p memobits-syntax --test g4_interpolation --test parser --test format_cases --test nesting_limit --no-fail-fast
cargo test --locked -p memobits-cli --test g4_interpolation --test g5_const --test f04_temporary_fields --test coalescing --test g2_try --test lsp --test named_argument_order --no-fail-fast
cargo test --locked -p memobits-analysis --test structs --test control_flow
cargo clippy --locked -p memobits-analysis -p memobits-resolve -p memobits-syntax --all-targets -- -D warnings
```

### B10 optional coalescing

2026-12-15, baseline `270b721`. Lower `a ?? b` to an exhaustive optional
match. Evaluate the fallback only on absence. Select generated outcome
patterns by their intrinsic variant even when a local shadows a constructor.
Preserve double postfix propagation and nested optional type syntax.
Astra 6.3 High found shadowing and contextual identifier cases, now covered
by [CLI regressions](../../../crates/memobits-cli/tests/coalescing.rs).
The B9 [Fast CI run](https://github.com/mhmtsnmzkanly/memobits/actions/runs/49593188057) passed.

Linux, Rust 1.99.0, B1 settings. All 40 CLI and 113 syntax tests passed,
none ignored. Formatting and Clippy passed. The
[guide](../../../examples/guide/README.md) passed 328 tests from source
and standalone test Wasm. Source, Wasmi, Wasmtime and Component returned
`Ok(i32(42))`.

```sh
cargo fmt --all -- --check
cargo test --locked -p memobits-cli --test coalescing --test wp20_s_gaps --test d3_optional_spellings --test g2_try --test lsp --no-fail-fast
cargo test --locked -p memobits-syntax --test parser --test format_cases --test g2_try --test nesting_limit
cargo clippy --locked -p memobits-analysis -p memobits-syntax --all-targets -- -D warnings
```

### B9 per-instance field defaults

2026-12-15, baseline `8bb235c`. Evaluate explicit fields in source order,
then omitted defaults in declaration order. Private initializers resolve
in the defining module and receive concrete generic arguments. Generic
defaults are checked at specialization. The [known limits](../../language/known-limits.md)
cover construction syntax. Astra 6.3 High checked aliases, visibility,
shadowing, generic types, ownership, repeated fixed-memory construction
and duplicate declarations. The B8 [Fast CI run](https://github.com/mhmtsnmzkanly/memobits/actions/runs/49590935746) passed.

Linux, Rust 1.99.0, B1 settings. All 47 CLI, 17 analysis, 67 parser and
50 resolver tests passed, none ignored. Formatting and Clippy passed.
The [guide](../../../examples/guide/README.md) passed 327 tests from
source and standalone test Wasm. Source, Wasmi, Wasmtime and Component
returned `Ok(i32(42))`.

```sh
cargo fmt --all -- --check
cargo test --locked -p memobits-cli --test field_defaults --test named_argument_order --test h3_generics --test bodyless_values --test lsp --no-fail-fast
cargo test --locked -p memobits-analysis --test structs
cargo test --locked -p memobits-syntax --test parser
cargo test --locked -p memobits-resolve
cargo clippy --locked -p memobits-syntax -p memobits-resolve -p memobits-analysis --all-targets -- -D warnings
```

### B8 bodyless values

2026-12-15, baseline `27a13e8`. A call to `Token()` previously produced
TE005. Resolve a bodyless nominal type, retain its constructor as a typed
fact and emit an empty aggregate with the original type ID. Preserve
lexical callables, type parameters and the explicit target of `Self()`.
Astra 6.3 High verified shadowing, aliases, loans, moves and fixed-memory
reuse. Associated calls through aliases remain a
[known limit](../../language/known-limits.md). Also corrected two
pre-B6b WP20 diagnostic expectations for noninteger range expressions.
The B7 [Fast CI run](https://github.com/mhmtsnmzkanly/memobits/actions/runs/49589472777) passed.

Linux, Rust 1.99.0, B1 settings. All 35 targeted CLI and 16 analysis tests
passed, none ignored. Formatting and Clippy passed. The
[guide](../../../examples/guide/README.md) passed 326 tests from source
and standalone test Wasm. Source, Wasmi, Wasmtime and Component returned
`Ok(i32(42))`.

```sh
cargo fmt --all -- --check
cargo test --locked -p memobits-cli --test bodyless_values --test wp20_s_gaps --test g8_complement_self --test contextual_units --no-fail-fast
cargo test --locked -p memobits-cli --test cli structs::
cargo test --locked -p memobits-analysis --test structs
cargo clippy --locked -p memobits-syntax -p memobits-analysis --all-targets -- -D warnings
```

### B7 contextual nominal unit variants

2026-12-15, baseline `6ff2008`. Imported units previously failed with
NE001 and equality against a short name produced TE005. Resolve possible
unit names after loading imports. Use the expected enum identity for
expressions, including either side of equality. Preserve the scrutinee's
role in pattern resolution. Exclude test functions from the ordinary value
environment. Astra 6.3 High verified import aliasing, re-exports, name
collisions, generic enums, test names and indirect match scrutinees.
The B6b [Fast CI run](https://github.com/mhmtsnmzkanly/memobits/actions/runs/49587791900) passed.

Linux, Rust 1.99.0, B1 settings. Formatting and Clippy passed. All 58 CLI,
50 resolver and 41 analysis tests passed, none ignored. The
[guide](../../../examples/guide/README.md) passed 325 tests from source
and standalone test Wasm. Source, Wasmi, Wasmtime and Component returned
`Ok(i32(42))`.

```sh
cargo fmt --all -- --check
cargo test --locked -p memobits-cli --test contextual_units --test d1_anonymous_shapes --test enums_cli --test lsp --test test_command --no-fail-fast
cargo test --locked -p memobits-resolve
cargo test --locked -p memobits-analysis --test anonymous_shapes --test enums --test match_enums
cargo clippy --locked -p memobits-resolve -p memobits-analysis --all-targets -- -D warnings
```

### B6b integer range values

2026-12-15, baseline `4400b97`. A failing syntax test reproduced SE002 on
`let r := 0..5;`. Intern distinct half-open and inclusive inline structs.
Evaluate bounds once and snapshot both fields before evaluating loop
modifiers. Preserve control transfers when the iterable never produces
an IR value. Astra 6.3 High verified 256 stored ranges across eight widths
and confirmed fixes for generic inference, temporary fields, shadowing
diagnostics and diverging iterables. The B6a
[Fast CI run](https://github.com/mhmtsnmzkanly/memobits/actions/runs/49585496374) passed.

Linux, Rust 1.99.0, B1 settings. The syntax and resolution suites ran
during development (213 passed). Rechecked all 72 parser and range cases
after factoring the syntax predicate. All 40 targeted CLI tests and 15
semver-resolver tests passed. The app declares its own `Range` alias.
Formatting and workspace Clippy passed. The [guide](../../../examples/guide/README.md)
passed 324 tests from source and standalone test Wasm. Source, Wasmi,
Wasmtime and Component returned `Ok(i32(42))`.

```sh
cargo fmt --all -- --check
cargo test --locked -p memobits-syntax -p memobits-resolve --no-fail-fast
cargo test --locked -p memobits-cli --test g3_ranges --test g5_const --test labelled_loops --test lsp --no-fail-fast
cargo clippy --locked --workspace --all-targets -- -D warnings
target/debug/mb test --project examples/apps/semver-resolver/project.toml | tail -1
cargo test --locked -p memobits-syntax --test g3_ranges --test parser
```

### B6a stepped and reversed loop headers

2026-12-15, baseline `fd8dc7a`. The original header rejected `step` with
SE002. Capture bounds and stride in written order, guard dynamic strides
and compute the exact last aligned element using an unsigned distance.
Use an owned scalar copy for borrowed inputs to avoid TE018 on a forward
`u64` cursor. Reject `+0` at compile time along with other zero literals.
Astra 6.3 High checked 256 cases across eight widths and confirmed the
borrowed-input and zero-step regressions on the rebuilt CLI. The B5
[Fast CI run](https://github.com/mhmtsnmzkanly/memobits/actions/runs/49583592286) passed.

Linux, Rust 1.99.0, B1 settings. Formatting and Clippy passed. All 72 syntax
and 21 CLI tests passed, none ignored. The [guide](../../../examples/guide/README.md)
passed 323 tests from source and standalone test Wasm. Source, Wasmi,
Wasmtime and Component returned `Ok(i32(42))`.

```sh
cargo fmt --all -- --check
cargo clippy --locked --workspace --all-targets -- -D warnings
cargo test --locked -p memobits-syntax --test parser --test g3_ranges
cargo test --locked -p memobits-cli --test g3_ranges --test labelled_loops --test lsp --no-fail-fast
```

### B5 postfix updates

2026-12-15, baseline `111f9c4`. The parser reported SE002 at the
terminator of an update. Recognize a pair of adjacent signs only before
a semicolon and expand to the existing compound assignment with integer
one. Preserve ordinary binary and unary signs, including `x--y`. Check
place evaluation, integer overflow and underflow, diagnostics and formatting.
Astra 6.3 High confirmed nominal AddAssign dispatch, nested index evaluation,
closure and tuple updates and rejection of invalid float and loan cases.

Linux, Rust 1.99.0, B1 settings. Formatting and Clippy passed. All 70 syntax
and 20 CLI tests passed, none ignored. The [guide](../../../examples/guide/README.md)
passed 322 tests from source and standalone test Wasm. Source, Wasmi,
Wasmtime and Component returned `Ok(i32(42))`.

```sh
cargo fmt --all -- --check
cargo clippy --locked -p memobits-syntax --all-targets -- -D warnings
cargo test --locked -p memobits-syntax --test parser --test f3_literals
cargo test --locked -p memobits-cli --test postfix_updates --test multiple_assignment --test labelled_loops --test lsp
```

### B4 labelled loops

2026-12-15, baseline `bfee77b`. The parser previously expected `in` after
the label. Resolve names to jump depths in the parser. Track reachable
break depths in flow analysis and select the target's cleanup boundary
in lowering. Verify label scope, match arms, conditions, iteration, early
exits and bounded memory. No new IR instruction or ABI is needed.

Astra 6.3 High reproduced an early-exit panic in range bounds, active
iteration loans at cleanup and confusion between same-named labels and
bindings in LSP definitions. Lowering now takes the cursor type from the
first evaluated operand, records the final loan uses before cleanup and
uses the selected loop's header or exit. The parser retains label locations
for editor queries. Repeated review verified all fixes, including 4,096
iterations of local and temporary collections with one fixed page.

Linux, Rust 1.99.0, B1 settings. The parser passed 65 tests and the selected
CLI suites passed 38, with no failures or ignored tests.
`cargo fmt --all -- --check` and
`cargo clippy --locked --workspace --all-targets -- -D warnings` passed.

```sh
cargo test --locked -p memobits-syntax --test parser
cargo test --locked -p memobits-cli --test fw05_control_flow --test g3_ranges --test c1_text_traversal --test labelled_loops --test lsp --test multiple_assignment --no-fail-fast
```

The [guide](../../../examples/guide/README.md) passed 321 tests from
source and test Wasm. All 12 modules passed formatting. Source, Wasmi,
Wasmtime and Component returned `Ok(i32(42))`.

### B3 multiple assignment

2026-12-15, baseline `6169777`. The parser rejected the first comma
before this change. Reuse ordinary assignment type checks and stage each
value in its own local. The [IR contract](../typed-ir.md#ownership-operations)
covers replacing an already initialized mutable owned parameter. The
validator requires a whole, consuming, same-type local move. Immutable
parameters and a second initialization remain invalid.

Astra 6.3 High found aliasing through labelled tuple slots and reborrowed
places, over-rejection of distinct fields behind dynamic indices, and a
parameter replacement failure. The corrected checks compare owner origins
and resolved slots. Repeat review confirmed rejection of overlapping List,
Box and array paths and bounded cleanup after 4,096 iterations. The
[CLI regressions](../../../crates/memobits-cli/tests/multiple_assignment.rs)
include a one-page early-return stress case.

Linux, Rust 1.99.0, B1 build settings. All checks below passed. The four
compiler packages passed 543 tests, the parser passed 64 and the CLI suites
passed 26. No tests failed or were ignored. The final Astra review verified
the nested List and Box cases against the rebuilt CLI.

```sh
cargo fmt --all -- --check
cargo clippy --locked --workspace --all-targets -- -D warnings
cargo test --locked -p memobits-ir -p memobits-ownership -p memobits-resolve -p memobits-analysis --no-fail-fast
cargo test --locked -p memobits-syntax --test parser
cargo test --locked -p memobits-cli --test grouped_bindings --test multiple_assignment --test lsp --test d2_record_owner_transport --test tuple_owned_temporaries --no-fail-fast
```

The [guide](../../../examples/guide/README.md) passed 320 tests from
source and test Wasm. All 12 modules passed formatting. Source, Wasmi,
Wasmtime and Component execution each returned `Ok(i32(42))`.

### B2 grouped bindings

2026-12-15, baseline `84cb3e7`. Expand simple binding groups in the parser
with distinct spans. Reuse existing block scope, type and ownership checks.
The parser previously reported SE002 at the first comma. Astra 6.3 High
review prompted clarification of cleanup and early exits. A guide assertion
checks that an ordinary `None` does not stop initialization.

Linux, Rust 1.99.0, same build settings as B1. Targeted checks passed.

- `cargo test --locked -p memobits-syntax --test parser` passed 63 tests,
  including disjoint spans, formatting and malformed group recovery.
- `cargo test --locked -p memobits-cli --test grouped_bindings --test lsp`
  passed two group tests and eight language server tests. Coverage includes
  evaluation order, early return, shadowing, moves and illegal writes.
- `cargo fmt --all -- --check` and
  `cargo clippy --locked -p memobits-syntax --all-targets -- -D warnings` passed.
- The [guide](../../../examples/guide/README.md) passed 319 tests from source
  and standalone Wasm. Source, Wasmi, Wasmtime and Component returned
  `Ok(i32(42))`. All 12 modules passed the formatter check.
- The workspace and light totals below apply to B1 only.

### B1 float suffix

2026-12-15, baseline `738f2bd`. The owner chose `f32`. Normalize decimal
`f` in the lexer and preserve the written text for diagnostics and formatting.
No new type, ownership operation, runtime conversion or ABI change is needed.
Three syntax tests failed before the change. The four `f3_literals` tests
and the CLI `float_shorthand` test now pass. They cover rounding, typed
constants, source and standalone execution, type conflicts, invalid suffixes
and radix boundaries. Astra 6.3 High found no required changes.

Linux, Rust 1.99.0, two jobs and two test threads, incremental compilation
and debug information disabled. All [local gates](verification.md#local-and-ci-checks)
passed with `-D warnings` for Clippy. The default workspace passed 2,233
tests and the light CLI passed 1,152, with zero failures or ignored tests.
The existing light-only `capped_fixture` warning remains. Both smoke
scripts passed. The [guide](../../../examples/guide/README.md) passed 318
tests from source and test Wasm. Source, Wasmi, Wasmtime and Component
returned `Ok(i32(42))`. Documentation checks covered 108 Markdown files
and nine routing tests.

### A4 tuple transport design

2026-12-15, baseline `a1e35ec`. Compared the guide's scalar-valued
KeyMap with the existing destructuring regression and IR owner predicate.
The [transport design](core-and-collections.md#record-only-tuple-transport)
covers extraction of a stored key with its count. This is a specification
only. The negative test and current compiler behavior remain in force.
The Astra 6.3 High review confirmed the revised discard lifetime.
`cargo test --locked -p memobits-analysis --test destructure record_tuples_without_direct_string_storage_keep_the_transport_gate`
passed (one test). The documentation checks passed for 108 Markdown
files and nine CI routing tests.

### A3 temporary receiver review

2026-12-15. Compared FW-07 and F04 with the
[ownership rules](../../language/rules.md#7-ownership-and-references),
[guide](../../../examples/guide/src/aggregates.mb) and
[receiver limits](../../language/known-limits.md#temporary-owners-f04).
No receiver rule or lowering changed.

- The [F04 suite](../../../crates/memobits-cli/tests/f04_temporary_fields.rs)
  exercises owned, borrowed and shared methods, including boxed receivers.
  The [memory suite](../../../crates/memobits-cli/tests/fw07_memory_stability.rs)
  covers normal and early exits. Boxed List mutation and direct temporary
  shares are supported, superseding the earlier F04d and projected-borrow
  restrictions.
- Negative cases now distinguish TE017 for unsupported temporary loans
  from TE006 for writes to temporary places. Added stored and indirect
  `share` cases. The nested Box test checks TE017 for a consuming receiver
  and runs the explicit `unbox` form from source and Wasm.
  Moving an owned fixed-array element or part of a named owner remains TE022.
- The [List tests](../../../crates/memobits-cli/tests/cli_cases/lists.rs)
  still gate some block-wrapped and indirect receivers. Discarding a block
  ending in a fresh List call (`{ make() };`) is a separate TE018 limitation.
  A1 covers moving a block-local owner into a consumer.

Local verification covered compiler revision `c00c733` with the A3 tests
on Linux, Rust 1.99.0, using the same settings as A2.

- `cargo test --locked --workspace --no-fail-fast` passed 2,232 tests,
  including all 25 F04 and 33 memory tests.
- `cargo test --locked -p memobits-cli --no-default-features --no-fail-fast`
  passed 1,151 tests. Both runs had zero failures and zero ignored tests.
  The light build still warns about the unused `capped_fixture` in
  `h4_box.rs`.
- `cargo build --locked -p memobits-cli` and
  `bash .github/scripts/cli-smoke.sh debug default` passed. The same build
  with `--no-default-features` and
  `bash .github/scripts/cli-smoke.sh debug light` passed, including the
  expected PE004 for `exec`.
- The [guide](../../../examples/guide/README.md) passed all 317 tests from
  source and standalone test Wasm. Source, Wasmi, Wasmtime and Component
  runs returned `Ok(i32(42))`. The executable language did not change.
- The [documentation checks](../../../.github/CI.md#documentation-checks)
  passed for 108 Markdown files and 9 routing tests.

### A2 diagnostic recovery

2026-12-15, based on `a15d6d2`. The resolver records the defining
`SymbolId` and the declaration containing each reference. This matters for
a trailing extension whose implicit target reuses the type declaration's
span. It also keeps an associated function's body separate from adjacent
receiver methods. Type facts supply selected methods, operators and
contextual enum constructors. Anonymous functions lower with their parent.

F38 follows reverse dependencies from a failed declaration through headers,
including default results. A failure in a body stops there. A program with
errors still cannot produce an artifact. The four-attempt validation limit
and the syntax and name-resolution gates are unchanged.

- [Resolver tests](../../../crates/memobits-resolve/tests/roots.rs) check
  use sites across shadowing and qualified calls, including the existing
  ME008 check when a type parameter shadows an imported function.
- [CLI tests](../../../crates/memobits-cli/tests/check_cli.rs) and
  [LSP tests](../../../crates/memobits-cli/tests/lsp.rs) cover shadowed
  locals, comments, strings, fields, re-exports, generic parameters,
  receiver selection, extension headers, closures and default results.
  The initial CLI and LSP regressions lost the independent BE001 on the
  baseline. Extension, closure and default-result cases also caught
  incorrect dependency edges during review.
- The [generic method suite](../../../crates/memobits-cli/tests/f4_followups.rs)
  caught a panic during recovery when an invalid method failed before
  specialization. Failed expressions now mark the use site even without
  a function ID. A child of an untyped closure is skipped with its parent
  without disabling recovery for independent functions.

Local checks on Linux with Rust 1.99.0 used two build jobs and two test
threads with incremental compilation and debug info disabled.
`cargo fmt --all -- --check`, `cargo check --locked --workspace` and
`cargo clippy --locked --workspace --all-targets -- -D warnings` passed.
`cargo test --locked -p memobits-resolve` passed 50 tests. The workspace
run includes 24 `check_cli`, 8 `lsp` and 9 `f4_followups` tests, all passing.

### A1 owner transfers

2026-12-15, based on `4db2049`. Each of the three new
[regression tests](../../../crates/memobits-cli/tests/fw07_memory_stability.rs)
failed with TE018 before the fixes. Each repeats 2,048 times from source
and in standalone Wasm capped at one page above its initial memory.

- A block keeps its local result available as a whole owner in the enclosing
  scope. Other owners still end in reverse order. The consumer can move the
  result directly, including into a tuple destructuring binding.
- Struct construction accepts a consumed local of the exact fixed array
  type when the elements are Lists and the enclosing owner is admitted.
  Moving an element out of a live array remains gated.
- Both `return [];` and a tail `[]` use the same whole List local before
  the return capture. The caller can push into the returned List.

The [guide](../../../examples/guide/README.md) covers these cases in
`tuples::move_block_local_tuple`, `collections::array_of_lists_in_a_struct`
and `collections::empty_list_result`. No language rule changed.

Local checks for `1130305` on Linux with Rust 1.99.0, two build jobs and two test
threads, incremental compilation and debug info disabled.

- `cargo fmt --all -- --check`, `cargo check --locked --workspace` and
  `cargo clippy --locked --workspace --all-targets` passed without warnings.
- `cargo test --locked --workspace --no-fail-fast` passed 2,221 tests
  with no failures or ignored tests, including the documented examples.
- `cargo build --locked -p memobits-cli` and
  `bash .github/scripts/cli-smoke.sh debug default` passed. The guide
  passed 317 tests from source and again from standalone test Wasm.
  Source, Wasmi, Wasmtime and Component runs returned `Ok(i32(42))`.
- `cargo test --locked -p memobits-cli --no-default-features --no-fail-fast`
  passed 1,141 tests. The existing `h4_box.rs` test emitted one warning
  because only the Wasmtime branch uses `capped_fixture`.
  `cargo build --locked -p memobits-cli --no-default-features` and
  `bash .github/scripts/cli-smoke.sh debug light` passed, including the
  expected PE004 for `exec`.
- The [documentation checks](../../../.github/CI.md#documentation-checks)
  passed with Python 3 (9 routing tests and 108 Markdown files).

### Call order and reproducible test builds

2026-12-15, based on `d1faeba`. The following local checks cover the compiler
through `14ff3d7` with the updated guide. See Full CI on the integration
revision for platform-specific results.

- `1cd784d` preserves the input order of explicit named arguments, then
  passes values in parameter order. In the two-argument example with
  side effects, the first argument is written as `b` and evaluates to 1,
  the second as `a` and evaluates to 2. The result is 21. Tests also cover
  snapshots of mutable locals, defaults, loans and double moves.
- `a718a62` numbers indirect-call signatures by output value ID and creates
  match-guard locals in binding ID order. The regression test reproduced
  unequal bytes before the fix. Five fresh guide test builds after the fix
  produced identical 784,692-byte files. The [comparison script](../tools/README.md)
  now records both application and test hashes.
- `14ff3d7` corrects the `drop` diagnostic for named owners. The language
  rules, inventory, examples and roadmap now separate supported cases
  from pending work. The inventory links to runnable evidence checked
  by the [CI routing script](../../../.github/CI.md).
- Rust 1.98.1 on Linux. `cargo fmt --all -- --check`,
  `cargo check --locked --workspace` and
  `cargo clippy --locked --workspace --all-targets -- -D warnings` passed.
  `cargo test --locked -p memobits-cli --test named_argument_order` passed
  both tests. `cargo test --locked -p memobits-wasm --test backend` passed
  all 26 tests. The [guide](../../../examples/guide/README.md) passed 314
  tests from source and standalone test Wasm. Source, Wasmi and Wasmtime
  returned `Ok(i32(42))`. The earlier records below describe their original
  snapshots.

### 2026-12-15 — ICE audit: user-reachable panics

- Triaged the `unwrap`, `expect` and `panic!` sites in code that reads user
  input: project manifests, lexer, parser and formatter, resolver,
  analysis front half, CLI arguments and files, and LSP message handling.
  About 60 sites were read and kept as invariants. They follow length or
  boundary checks, canonical paths, validated artifacts or checker facts.
  Lowering `expect`s that depend on the checker are covered by the new
  robustness test rather than rewritten.
- Fixed the following confirmed internal compiler errors. Each has a
  regression test:
  - `mb analyze FILE` with a generic function panicked with
    `Option::unwrap()` on `None` in the standalone checker. It now reports
    TE015 "generic functions require module resolution; check them in a
    project".
  - Deep nesting, from about 200 to 300 levels in unoptimized builds,
    overflowed the stack in the parser and later recursive passes and
    aborted the process. Examples are parentheses, blocks, prefix
    operators, long operator, call or `else if` chains, types and
    patterns. The parser now limits nesting to `MAX_NESTING` (256) and
    reports one SE002 "syntax nesting is too deep". The CLI runs commands
    and LSP requests on a 256 MiB thread stack, so input just below the
    limit passes check, run, fmt and ownership in debug builds.
  - An LSP `Content-Length` of `usize::MAX` panicked the reader thread
    with capacity overflow and left the server hanging. Messages over
    64 MiB are now a read error, and `mb lsp` exits with it.
  - A panic in an LSP request handler left the request unanswered and
    blocked exit. Handlers now run under `catch_unwind` and answer with
    JSON-RPC error -32603. A panic in semantic diagnostics keeps the
    syntax diagnostics and logs to stderr.
- `crates/memobits-analysis/tests/robustness.rs` runs deterministic
  truncations and byte or token edits of every `examples/**/*.mb` file
  through parse, format, constant folding, control flow, types, lowering
  and ownership. It also mutates four example projects through package
  loading, resolution, type checking and diagnostic lowering, runs
  malformed `project.toml` files, and checks near-limit nesting through
  every stage. It takes about 20 s.
  - An exploration run with `MB_ROBUSTNESS_SCALE=6` covered all sources.
    A run with `MB_ROBUSTNESS_SCALE=2` covered all 63 example projects.
    Neither found further panics. Mutated mini-games modules take 10 to
    20 s each in debug builds, which is slow but not a hang.
- Workspace tests (2,174 passed, 0 failed), Clippy and fmt check passed.
  Known limits document the nesting limit and the standalone generic
  rule.

### 2026-12-15 — F38 recovery from declaration errors

- Diagnostic recovery now attributes each type error to the innermost
  declaration that contains it (function, method, extension header, type,
  interface, constant or import) instead of accepting only body errors.
  A body error skips that body. A declaration error marks the declaration
  as failed and, by name, every declaration whose signature mentions it,
  transitively; every body that mentions a failed name is skipped.
  Method names match only after `.` or `::`, and binding positions are not
  references. The approximation can skip independent code but does not
  lower code that refers to a failed declaration.
- Functions with failed declarations, including those without a
  representable IR signature, keep their IDs as unreachable placeholders
  without parameters. A body that still fails to lower or validate is
  skipped too (bounded retry) and its errors are not reported. Ownership
  analysis only runs on a program that validated; no artifact is emitted
  and diagnostic codes are unchanged. The work lives in
  `crates/memobits-analysis/src/lower/recovery.rs`.
- Soundness of the name approximation: a value of a failed type can reach
  a body only through a declaration whose signature names that type, and
  that declaration is then failed as well. Calls name their callee, except
  implicit interface dispatch (operators, iteration, interpolation); such a
  call to a failed function reaches its placeholder, which has no
  parameters, so IR validation rejects the caller and the retry skips it.
  Signatures of body-only failures are valid, so they do not propagate.
- The lowering retry stops when no further function can be skipped and
  is bounded at four whole-program lowerings. Validation reports every
  failing function at once, so one retry usually suffices. When the bound
  runs out, no ownership diagnostics are added, as before this change.
- The follow-up to replace the lexical scan was completed in
  [A2](#a2-diagnostic-recovery).
- Name-resolution and syntax errors still stop before type checking, and
  diagnostics without a source location keep the phase gate.
- New CLI tests cover a bad signature, a bad field type, a bad extension
  header and a bad method signature beside an independent ownership error for
  check, build, run, test and ownership-project, plus a two-module project in
  which dependents of the broken declaration report nothing further. A new
  LSP test publishes exactly the declaration error and the independent
  ownership error.
- Verified locally: `cargo test --locked -j2 --workspace` (2,156 passed),
  Clippy with all targets, `cargo fmt --all -- --check`, and the guide
  (307 passed). Remote CI was not run.

### 2026-12-15 — F39 temporary tuple destructuring

- Heap-owning tuple destructuring now accepts owned `if`, `match`, block,
  tuple-literal and `?` results in addition to named locals, calls and
  `try`. Lowering already stages a non-local heap tuple in one hidden
  cleanup-tracked local before extraction; only the checker gate changed.
  Field and index projections stay rejected (TE022 for a named owner,
  TE017 for a temporary projection); moving a named tuple inside a branch
  still makes later use BE001.
- Regression tests: `memobits-analysis/tests/destructure.rs` (lowering,
  TE017/TE022, BE001) and a memory-capped source/Wasm loop in
  `fw07_memory_stability.rs` covering wildcards, nested patterns and an
  early `return` from a branch. Guide test
  `tuples::destructure_temporary_branch_block_and_literal_tuples`.
- Separate pre-existing gap recorded in known limits: a block tail that
  moves a block-local heap owner (`{ let x := pair(); x }`) fails IR
  validation (TE018) for any binding.

### 2026-12-15 — F04 index and Box chain field moves

- The temporary owner chain for field moves (`temporary_owner_chain` in
  `types/arrays.rs`) now continues through `Box` levels at any depth and
  through one index of a temporary List, directly or as a List field moved
  out of a temporary owner. Each Box level is unboxed through the existing
  `take_box_value` path and each List level uses the existing checked
  `ListRemove` path, so no new IR or cleanup registration was added.
  Every level is reference-free and consumed whole; siblings, remaining
  elements and Box storage are released once.
- Still gated: named owners and named Boxes (TE022), fixed-array elements
  of a temporary array (TE022; the IR has no array element extraction),
  stored temporary borrows (TE017), writes to temporary places (TE006).
  Moving a named Box into a branch result consumes it (BE001 on later use).
- Regression tests: `f04_temporary_fields.rs`
  (`move_fields_through_temporary_list_indices_and_box_chains`, source,
  Wasm, RE007 bounds trap, negative codes) and a memory-capped loop with
  an early exit inside the index in `fw07_memory_stability.rs`. Guide test
  `aggregates::move_fields_through_temporary_indices_and_boxes`.

### 2026-12-15 — BE005 overlapping-loan audit

- Ran a matrix of about sixty source programs over struct, tuple, Box,
  enum, fixed-array and List projections, call arguments, live loans,
  loops, compound assignment, `swap` and closures. No defect was found:
  every accepted disjoint shape (distinct fields at any depth, below Box
  and below dynamic List indices; distinct constant indices; sibling reads
  in one call) already passes, and every remaining BE005 matches an
  intentional rule from the decisions log or the FW-04a guardrails (same
  place or prefix, uncertain dynamic indices outside `swap`, enum variants
  sharing storage, List mutation while an element or iteration loan is
  live, whole-owner loans, whole-variable closure captures). No ownership
  code changed.
- Classification recorded in known limits; the matrix is pinned by
  `be005_audit_matrix_for_list_box_and_closure_projections` in
  `memobits-analysis/tests/disjoint_loans.rs`. Corrected the stale R1
  `swap` note in implementation details (dynamic indices are F32-supported).
- Unrelated gaps observed while building the matrix, not BE005: a fixed
  array of Lists inside a struct (`type G { rows: array<List<u32>, 2> }`)
  and a tail `[]` List literal as a function result fail IR validation
  (TE018); a block tail moving a block-local heap owner also fails (TE018).

### 2026-12-15 — MEM-01 scoped KeyMap read and read-only primitive projection loans

- Scope: handoff step 1. `KeyMap.read<R>(borrow self, key: borrow K,
  reader: borrow fn(borrow V) -> R) -> R?` lends the stored value to the
  reader for the duration of the call. A hit returns `Some(result)`; a miss
  returns `None` without calling the reader. Length, capacity and the stored
  key are unchanged. No escaping reference, mutable lookup, raw pointer,
  silent String copy or remove-and-reinsert was added.
- Probes in a scratch consumer: a constrained copying lookup is not
  expressible because standalone `extend` has no generic parameters
  (`extend KeyMap<K, i32> where K: ...` is SE002) and there is no `Copy`
  bound. The callback compiled for String values but rejected `V = i32`,
  because `.borrow()` of a primitive field or element was TE017. Lending the
  whole `(K, V)` pair through a function value hit LE900.
- Compiler change: read-only `.borrow()` of a primitive field or element of
  a named owner (`p.x`, `m[i][j]`, `items[i].1`) is now admitted by the
  checker. Lowering, IR validation and Wasm already handled the loan; the
  ownership pass treats it as a loan on the owner, so a write to the place,
  a move of the owner and List push/clear while it is live are BE005, and a
  disjoint sibling write is allowed. `.share()` of a primitive projection
  stays TE017. No validation was relaxed.
- Safety of the read: returning the borrowed value from the reader is
  TE017, a reader closure that mutates its captures (including the map) is
  TE017 because the parameter is `borrow fn`, and String `.copy()` is TE017.
- Tests: guide `collections::key_map_reads_values_without_removing_them`,
  `collections::key_map_reads_copyable_values` and
  `ownership::borrow_primitive_fields_and_elements` (310 guide tests);
  `alloc_layer::key_map_reads_lend_values_without_removal_under_a_fixed_pool`
  (4,096 reads in one fixed page, no memory growth, source and standalone
  Wasm, plus the four rejected forms); `nesting_cli` runs and BE005 cases;
  updated analysis gate tests in `array_results.rs` and `struct_mutation.rs`.
- Guide source, standalone Wasm (run and exec, 3,700 bytes) and component
  (4,066 bytes) returned Ok(i32(42)). The test artifact passed all 310 tests.
- Compatibility: programs that were rejected with TE017 for a primitive
  `.borrow()` now compile; no accepted program changes meaning. The TE017
  message now names mutable primitive references.
- Next: TE017 nested owned tuple destructuring (handoff step 3), then scoped
  mutable access.

### 2026-12-15 — TE017 record and String tuple destructuring and transfer

- Scope: handoff step 3. Minimized with `type Note { id: u32, note: string }`
  and `(Note, string)`: `let (key, value) := pair;` and an owned call
  parameter of that type both reported TE017 ("nested String-owning
  aggregates other than tuples"). The IR transport rule and the Wasm
  validator already admit a tuple that owns a String directly, and lowering
  already stages, extracts and releases such tuples like `(string, string)`.
  Only the checker gate was stricter.
- Change: the checker now admits a nominal record field accepted by the
  shared `memobits_ir` transport rule when the tuple itself owns String,
  List or Box storage directly, through a nested tuple, or through an
  owning enum or array. Destructuring and owned call arguments share the
  gate. Lowering, ownership and Wasm validation are unchanged; no owner is
  registered twice (the analysis test asserts zero end markers for the
  consumed tuple and one each for the record and the String).
- Still TE017: tuples whose only heap owners are records, such as
  `(Note, i32)` or `((Note, i32), string)`. Their by-value transport is
  LE900 at the Wasm boundary, so admitting them needs an IR transport rule
  change, not a checker change. `KeyMap<K, i32>` entries with String-owning
  keys therefore still need `entry.0`/`entry.1`. Using a destructured local
  tuple again is TE018 (IR validation), the same as for `(string, string)`.
- Tests: `destructure.rs` (local, call, discards, nested tuple, cleanup
  markers, `(Named, u32)` gate); `tuple_owned_temporaries.rs` runs 4,096
  iterations of destructuring, discards, owned-call transfer and early
  returns in one fixed page from source and standalone Wasm; guide
  `tuples::destructure_record_and_string_tuples` and the KeyMap guide now
  destructure a taken `(KeyedNote, string)` pair (311 guide tests).
  Whole-pair retry through `try_insert_entry` is unchanged.
- Compatibility: only previously rejected programs change. The message for
  the remaining gate is unchanged.
- Next: scoped exclusive mutable access (handoff step 2), or an IR transport
  rule for record-only tuples if demand appears.

### 2026-12-15 — Verification of both slices; scoped mutable access left open

- At 26943db: `cargo test --locked -j2 --workspace` passed 2,157 tests
  (0 failed, 0 ignored). Clippy (`--workspace --all-targets`) and
  `cargo fmt --check` were clean. `mb fmt --check` passed for the collections
  library and the guide. The guide passed 311/311 tests. Guide source,
  standalone Wasm (3,700 bytes, run and exec) and component (4,066 bytes)
  runs all returned Ok(i32(42)). The light build and remote CI were not run.
- Handoff step 2 (scoped mutable access) is still open. A scratch
  `update<R>(share self, key: borrow K, writer: borrow fn(share V) -> R) -> R?`
  worked for String values. Appending and replacing through the writer both
  worked. A writer capturing the map gave BE005, and returning the reference
  gave TE017. `V = i32` fails because `.share()` of a primitive field or
  element is still TE017. Shipping `update` needs a decision on mutable
  primitive projection references, plus tests for early returns and later
  reuse. That is more than a small change, so it was not done here.

### 2026-12-15 — WP-04b/04c/04d follow-up: backend and adapter refactor

Branch `wp/backend-refactor` from `853fec8`. This refactor preserves
behavior and does not change the language.

- Split `crates/memobits-wasm/src/emit.rs` (4,676 lines) into `emit/`
  without changing any function body. The new modules are `function`
  (241 lines), `instructions` (2,621), `control` (267), `arithmetic`
  (497), `operands` (239), `memory` (85), `strings` (228), `cleanup`
  (513) and `mod.rs`. Only `pub(super)` changed to `pub(crate)`.
  `instructions.rs` still holds the single `compile_instruction` match.
  Splitting that function needs a separate change.
- Component adapters now share `component/adapter_emit.rs` and
  `component/list_shape.rs`.
  - `adapter_emit.rs` holds `reserve`, the header-based `cabi_realloc`
    body, primitive loads and stores, import indices and header size.
  - `list_shape.rs` holds List depth, leaf, supported elements and the
    `(depth, width, strings)` shape.
  - Removed three realloc bodies, three `reserve` copies, two load/store
    pairs, two `list_shape` copies and the repeated List traversal
    helpers (304 lines added, 520 removed). The record adapter keeps its
    alignment-aware realloc and depth-limited recursion check.
- The Wasm backend has no intrinsic or operator string dispatch because
  the IR carries typed instruction kinds and `BinaryOp`. Host console
  imports now map once to a typed `ConsoleImport` in
  `crates/memobits-wasm/src/host_imports.rs`. `entry_adapter.rs` compares
  Option variants against `EntryOutcome::Option.variants()`.
- String-keyed method and operator dispatch remains in the analysis
  crate and was not changed here:
  - `types.rs` 4424, 4490, 6025-6034, 9078-9147
  - `lower.rs` 469, 1717/1722, 2077-2169, 2445-2457, 5013-5281, and
    operators at 2972-3456, 4832-4900, 5648-5707
  - `lower/calls.rs` 142-143, 415
  - `types/lists.rs` 176-251
- Byte identity: every `examples/**/project.toml` (63 projects) was
  built as core, `--tests`, `--lib` and `--component` by the base `mb`
  and by the branch after each step. Of 252 attempts, 159 produce Wasm
  and 93 are combinations the CLI rejects. All sha256 hashes and failure
  messages match after steps 1, 2 and 3, except the guide `--tests`
  artifact. That artifact varies between runs of the base compiler
  itself (see the known issue below). With `getrandom` preloaded to
  return fixed bytes, base and branch both produce
  `79c499384c43f9b289f270c47536306bc1adefbc0409a902d543fc93e6388a7c`.
  With the sorted-iteration patch below applied temporarily to both
  binaries, both produce `3cb0c9ec…2cbe07a`.
- Verification on the final code tree (the step 3 commit; later commits
  change only documentation):
  - `cargo test --locked -j2 --workspace`: 163 test binaries, 2154
    passed, 0 failed, 0 ignored.
  - `cargo clippy --workspace --all-targets`: no warnings.
    `cargo fmt --all -- --check`: clean.
  - Guide test: 307 passed, 0 failed. Source, standalone Wasm
    (3,700 bytes) and component exec (4,066 bytes) returned
    Ok(i32(42)).
  - The light (`--no-default-features`) build, the smoke script and
    remote CI were not run.

#### Backend investigation

Wasm output for the guide
`--tests` artifact is not deterministic. `module_encode.rs` gives
indirect-call signatures their type indices while iterating
`calls: HashMap<u32, Signature>` (about line 252). Sorting that
iteration alone does not remove the variation. In one function two
locals still swap (`local.set 6`/`7`) between runs, so a second
hash-order dependency exists upstream of emission. Three builds of the
same binary gave three different hashes, with the same size and about
24 bytes differing.

### 2026-12-15 — Typed analysis dispatch and compile_instruction split

Branch `wp/analysis-typed-dispatch` from `cf3cf1e`. Behavior-preserving
refactor with no language changes.

- **Part B (`compile_instruction` split)**: Split
  `crates/memobits-wasm/src/emit/instructions.rs` (2,621 lines) into
  `crates/memobits-wasm/src/emit/instructions/` (`mod.rs`, `lifetime.rs`,
  `scalar.rs`, `strings.rs`, `lists.rs`, `places.rs`, `calls.rs`)
  grouped by instruction family, without changing any emitted bytes.
- **Part A (typed analysis dispatch)**:
  - Added `BuiltinMethod` in `crates/memobits-analysis/src/types/facts.rs`
    and `builtin_method: Option<BuiltinMethod>` on `ExpressionFact`.
    `crates/memobits-analysis/src/types.rs` now records the selected
    built-in method (`to_u32`, `borrow`/`share`, `copy`, `validate_utf8`,
    `to_utf8_string`, `view_str`, `contains`/`index_of`,
    `is_some`/`is_none`/`is_ok`/`is_err`, `List` methods including
    `List::len`, and `String::push_str`) once during type checking.
  - Updated `crates/memobits-analysis/src/types/lists.rs` (`list_mutation`)
    to dispatch on `BuiltinMethod` rather than re-matching method name
    strings.
  - Updated `crates/memobits-analysis/src/lower.rs` and
    `crates/memobits-analysis/src/lower/calls.rs` to consume
    `builtin_method` and `string_method` (including `StrOp::Concat` in
    `is_concat_call` and `BuiltinMethod::Reference` in argument
    forwarding), removing the string-keyed method dispatch in
    `ExprKind::Call`, `lower_outcome_predicate`, `lower_collection_read`,
    `lower_expression_statement`, `is_direct_string_call`,
    `lower_with_temporary_owner`, and `StatementKind::Assign`.
  - Reused `unary_overload` and `comparison_overload` from
    `crates/memobits-analysis/src/types/operations.rs` in `types.rs` for
    `Neg` and `PartialOrd`, added `negated_operators: Vec<ExprId>` on
    `FunctionFacts` for overloaded `!=`, and replaced the duplicated
    10-string compound-assignment lists in `lower.rs` with
    `operator != "="` plus `selected_assignments`.
- **Remaining string sites and why**:
  - `types.rs` `integer_method` (`name: &str` parameter) and
    `match_pattern_binding_type` (`binding == name`): diagnostic formatting
    and pattern-variable identifier equality, not method/operator dispatch.
  - `lower.rs` `operator == "="` / `operator != "="` and
    `lower/operations.rs` `binary_op`/`unary_op`, plus `operator == "-"`
    (negative integer minimum literal) and `"&&"`/`"||"` short-circuit
    branching: syntax-level operator distinctions on `memobits-syntax`
    AST nodes for primitive arithmetic/control flow (kept direct without
    dynamic dispatch).
  - `types.rs` `field_read` (`expr_impl` built-in method resolution):
    initial name lookup on `ExprKind::Field` where built-in shadowing
    and precedence are decided once.
- **Byte identity**: All 63 `examples/**/project.toml` projects were
  built as core, `--tests`, `--lib`, and `--component` with
  `target/mb-base` and `target/debug/mb` after each of the 3 code steps.
  Excluding the known nondeterministic `examples/guide/project.toml`
  `--tests` artifact, all 251 attempts (158 Wasm produced, 93 rejected)
  matched in sha256 hash and failure output after every step.
- **Verification**:
  - `cargo test --locked -j2 --workspace`: 164 test binaries, 2215 passed,
    0 failed, 0 ignored.
  - `cargo clippy --workspace --all-targets`: no warnings.
  - `cargo fmt --all -- --check`: clean.
  - `target/debug/mb test --project examples/guide/project.toml`:
    313 passed, 0 failed.
  - Guide run as source, standalone Wasm (build + run + exec, 3,700 bytes),
    and component exec (4,066 bytes) all returned `Ok(i32(42))`.
  - Not run: light (`--no-default-features`) build, smoke script, and
    remote CI.
