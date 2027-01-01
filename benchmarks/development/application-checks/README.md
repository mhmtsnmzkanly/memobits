# Application acceptance checks

From the repository root with Python 3.11+, Node, Playwright, Chromium and matching
built tools, run the following command. The defaults use the workspace release
compiler and debug runtime. Set `MEMOBITS_MB` and `MEMOBITS_RUNTIME` to override
both paths. Playwright must resolve from the script directory or `NODE_PATH`.
Use a local development machine where loopback listeners are allowed.

```sh
python3 benchmarks/development/application-checks/run.py
```

The driver prints binary hashes and removes temporary guest builds, databases
and browser profiles. An assertion or failed child process fails the run.

| Workload | Oracle | Boundary |
| --- | --- | --- |
| [CLI import](../../../examples/data/import-stream/README.md) | Independent byte fingerprint, exact totals, guest result and absence of a summary after malformed JSON | 42 alignments around the 4096-byte input block, 12 invalid cases, 1,000 and 10,000 CSV rows, binary input and loopback submission. Numeric CSV and two-field JSON only. |
| Portable import | Same compiled fixture returns 42 in Wasmi, Chromium page and Worker | Fixture uses parser sources with one-byte JSON chunks. It excludes console I/O. |
| [Stock](../../../examples/services/stock-service/README.md) | Big-endian exports and SQLite ledger checked independently | Duplicate references return 409 even after a killed process. The interruption follows a successful response. A failed write can be retried after restoring valid SQL. |
| [Board](../../../examples/services/board/README.md) | Two Chromium contexts observe state transitions from the actual server | Loopback SSE and reconnect exercise. The board requires a server. |
| [Packaged notebook](../../../crates/memobits-runner/web/platform/README.md) | IndexedDB values survive closing every tab and reopening offline in the same browser context | Same-origin stale edits use the last completed save. Keyboard save, mixed Unicode, 4096/4097 bytes and a synthetic quota exception on IndexedDB put. |

Use `--soak 600` or `--soak 3600` to extend the restarted stock process.
It checks the persisted product balance roughly once a second, with five
reads in a burst every 60 iterations. Linux reports process RSS at each burst.
These samples include the engine and host. They cannot establish peak live
guest bytes or prove leak freedom. Debug runtime timings have no release
performance guarantee. Existing policy turn limits remain in force.

Further evidence needed includes exact importer error offsets, grapheme
segmentation, partial writes, a real full disk, transaction interruption
before acknowledgement, schema migration, browser eviction, cross-version
offline upgrades, concurrent edit resolution, and long simulation runs.

## Rendering, bytecode and offline orders

Run these independent probes from the repository root with the release
compiler on PATH. The compute comparison needs GNU time on Linux. The
browser checks need Node and Playwright with Chromium. Use the default
build of mb-runtime for Depot.

```sh
python3 -B benchmarks/development/application-checks/compute.py
node benchmarks/development/application-checks/raster-png.mjs
python3 -B examples/apps/mini-vm/verify.py
python3 -B examples/services/offline-stock/serve.py --verify
```

[compute.py](compute.py) builds the same project twice per configuration,
checks deterministic artifacts and compares source, Core on Wasmi and
Wasmtime, and Component on Wasmtime. A uses the default compiler settings.
B adds `--optimize`. Each pair of successful runs starts fresh processes.
The twelve samples per arm include process launch, engine preparation,
guest execution and shutdown. The first number is elapsed milliseconds,
the second peak process RSS in KiB. Failures are checked separately. One
session is a screening run. Recheck with A/A controls before attributing
small differences to an optimization.

The [raster and PNG check](raster-png.mjs) renders turn 38 in Node, checks
that the image changes and returns after 256 turns, encodes it through
the Memobits CLI on Wasmtime, then compares all 64,000 pixels using Wasmi
and Chromium's built-in PNG decoder. Pass an unused output filename as
the first argument to keep the PNG. The [Beacon](../../../examples/apps/cpu-raster/README.md)
browser check also tests animation and export via the codec Worker.
The [interpreter](../../../examples/apps/mini-vm/README.md) has an
independent arithmetic oracle and byte-position checks.
[Depot](../../../examples/services/offline-stock/README.md) uses a private
temporary database and Chromium profile for its verification.

### Compare Mini revisions

With the same default release compiler and GNU time on Linux, extract
the original source to a new temporary directory. This probe excludes
the browser compiler library. The input sums 0 through 499 and must print
124750. Each arm gets twelve fresh-process builds with distinct output paths
and twelve fresh-process samples per engine. Repeated builds within an
arm must produce identical Wasm bytes. Wasmi fuel
is measured separately by locating the first successful integer budget.

```sh
work=$(mktemp -d)
git archive 76725807 examples/apps/mini-vm | tar -x -C "$work"
python3 -B benchmarks/development/application-checks/mini-revisions.py "$work/examples/apps/mini-vm"
```

The original Core CLI occupied 22,995 bytes. The expanded interpreter
occupied 49,644 bytes on the same local toolchain. Minimum Wasmi fuel rose
from 15,537,589 to 28,933,395. Moving uncommon instructions behind a
separate branch and delaying source position reads increased that budget
further in the tested variants. Keep the direct dispatch for now.
These figures cover the interpreter running inside Wasm. They do not
measure the speed of the small standalone files generated by Mini.

### Compare compiler revisions on unchanged Mini source

Save the earlier release CLI before rebuilding and supply its absolute path
as `BASELINE_MB`. Place the current release CLI on PATH. The current runner
executes both artifacts so the fuel meter and engine versions stay fixed.
Build timing reads child output through pipes until EOF. Older Linux
measurements using Python's timed wait without pipes could include polling
delays near 32 or 64 ms. Do not compare those build medians directly
with results from the updated harness.

```sh
python3 -B benchmarks/development/application-checks/mini-revisions.py \
  examples/apps/mini-vm --baseline-mb "$BASELINE_MB"
```

With the application at `d33a2282`, forwarding single-use comparisons to
Wasm branches reduced the CLI artifact from 49,644 to 48,068 bytes and
minimum Wasmi fuel from 28,933,395 to 27,179,391. The emitter can also
forward adjacent scalar copies and constants. It stops at calls and stores,
keeps shared results materialized and skips this transformation during
debug probing. No arithmetic, bounds or lifetime checks are removed.
Fuel measures the engine's budget. Measure elapsed time separately because
the fresh process also pays startup, validation and engine translation costs.

### Local compaction and control flow

Using the release CLI from `2220cf3f` as the baseline above and unchanged
inputs, three series of twelve builds per arm gave identical bytes within
each arm. The command uses the default pipeline. The separate automatic
wide comparison inliner is opt-in and did not contribute to these numbers.

| Measure | Before | After |
| --- | ---: | ---: |
| Mini Core bytes | 48,068 | 41,105 |
| Mini declared Wasm locals, all functions | 2,608 | 544 |
| Mini maximum locals in one function | 1,217 | 165 |
| Mini minimum Wasmi fuel | 27,179,391 | 23,029,272 |
| Mini build median (ms) | 64.06 | 65.07 |
| Mini fresh Wasmi process median (ms) | 5.59 | 5.39 |
| Mini fresh Wasmtime process median (ms) | 100.02 | 106.05 |
| CPU raster Core bytes | 30,590 | 28,432 |
| CPU raster declared Wasm locals, all functions | 1,162 | 302 |

The local counts exclude parameters. They measure declarations rather
than linear memory or engine RSS. Peak process RSS medians in KiB were
10,304 to 10,368 for Wasmi and 35,912 to 35,430 for Wasmtime. Fresh-process
timings varied across series. In particular, Wasmtime startup and execution
together took longer in this sample. The emitter decodes and repacks
eligible functions once at build time. See the
[compaction rules](../../../docs/compiler/research.md#wasm-temporaries-and-forward-control-flow).

A separate release harness reused one instance per arm and engine with
in-memory console callbacks and no engine fuel meter. It checked the sum
and success result on every invocation. After 16 warmups per arm it
alternated 24 batches of 25 calls per arm. Median batch time per call
went from 702 to 538 µs on Wasmi and from 44.92 to 44.78 µs on Wasmtime.
These timings include the callbacks and output checks. They exclude module
loading, translation and instantiation.

### Emitter allocation comparison

Against release `e30a4a85`, all ten Core outputs (Mini plus the nine
[guest pair](../guest-pairs/run.py) artifacts) retained identical hashes.
Chromium 161 matched seven RGB pixel hashes and compared 768 states over
38,436 Gelgit ticks. The table uses Linux wait4 user plus system CPU time
and elapsed time from the same 24 fresh builds per arm after four warmups.
The last column is cumulative heap allocation in a separate glibc
libmemusage probe, in decimal MB. Peak heap remained unchanged.

| Project | CPU ms before / after | Elapsed ms before / after | Heap MB before / after |
| --- | ---: | ---: | ---: |
| Mini CLI | 30.89 / 31.13 | 33.59 / 33.26 | 43.62 / 43.22 |
| RGB Art | 17.28 / 17.32 | 20.38 / 18.57 | 14.48 / 13.73 |
| Gelgit V2 | 49.54 / 44.69 | 65.12 / 63.29 | 58.38 / 55.99 |

Timing varied with load. In the separate guest-pair run Gelgit elapsed
time rose from 46.58 to 51.16 ms and Art fell from 20.44 to 17.80 ms.
These samples support a reduction in cumulative allocations. They do not
establish a consistent build speedup.

A metered Wasmtime probe rotated the pre-compaction Mini artifact and two
identical post-compaction copies through all six orders, 24 trials per arm.
Median module creation took 56.68, 57.36 and 56.52 ms respectively.
Engine setup took about 0.015 ms, linking and instantiation 0.10 ms and
the first checked call 0.08 ms. This excludes CLI startup and file I/O.
The difference between identical copies exceeded the apparent regression
from the old artifact to the first copy. Keep the existing engine and fuel
policy until a repeatable cause emerges.

## Integration findings

- In Regatta's OBJ scanner a cursor passed as `share u32` cannot be
  used directly as an array index (TE007). Use `bytes[pos.copy()]` to
  snapshot the scalar without changing the cursor's access mode.
- Mini transports signed results through the web list adapter as u32
  bits. Compare signed i32 results after conversion, including negative
  values, before handing out a standalone module.
- Depot's sparse balance benchmark times SQL reads on one open connection.
  Measure full history replay and HTTP separately before attributing a
  service speedup to the covering index.

## Compiler phase measurements

Run from the checkout root. Keep a copy of the instrumented baseline CLI
for comparisons. With one executable this measures just the current build.

```sh
cargo build --locked --release -p memobits-cli --features compiler-metrics
python3 -B benchmarks/development/application-checks/phases.py target/release/mb
```

For two revisions pass both executables in order. Add `--fixtures .local-design`
only when the local RGB Studio and Gelgit V2 sources are available. The
probe alternates order, discards two warmups per compiler, and compares
the complete Wasm digest across all builds. It measures normal fresh Core
builds with unique outputs. Avoid cache hits for this breakdown.

- Driver covers the command outside measured scopes, including project
  loading. It excludes process startup and launching the compiler thread.
- Resolve excludes lexing and parsing. Parse includes syntax rewrites.
  Semantics covers resolved project type analysis. Lower includes IR
  construction. Verify measures program validation and heap verification.
- Ownership covers move and loan checking on validated IR. Wasm covers
  backend work outside the nested checks and module encoder. Encode includes
  function body emission and local compaction.
- Package covers post-emission metadata, dependency handling and release
  of project state. Publish measures the artifact write path.

Each scope stops charging time and allocations while a child runs.
Elapsed time is wall time on the compiler thread. Process-wide atomic
counters include concurrent worker allocations during the active scope.
Each allocation, zeroed allocation and resize counts one request at its
requested size. Frees do not subtract bytes. The byte count is neither
resident memory nor peak heap. Counter overhead affects elapsed time,
especially in parallel code. Compare plain release binaries separately.

### Ownership allocation comparison

Compared with `59ac5c4a` plus the same probes, the ownership changes
preserved all three Core digests. Counts below are medians of 12 paired
instrumented builds. Requested MB are decimal cumulative requests, including
the full new size of each resize. The final column uses 24 separate
uninstrumented builds per arm after four warmups, timed through process
exit on Linux. They include compiler startup and output writes.

| Project | Ownership requests | All requests | All requested MB | Plain elapsed ms |
| --- | ---: | ---: | ---: | ---: |
| Mini CLI | 127,436 → 43,039 | 195,424 → 111,027 | 46.39 → 22.03 | 30.14 → 23.18 |
| RGB Studio Art | 31,373 → 20,940 | 76,202 → 65,769 | 16.40 → 14.20 | 16.41 → 15.85 |
| Gelgit V2 | 165,124 → 103,425 | 293,664 → 231,965 | 63.08 → 46.58 | 41.42 → 36.61 |

The [loan pass](../../../crates/memobits-ownership/README.md) now keeps
the converged entry rows during provenance propagation, then releases
them before replay. This trades some overlapping storage for less copying.
Median peak process RSS in KiB changed from 19,944 to 19,816 for Mini,
remained at 18,176 for Art and changed from 24,876 to 25,004 for Gelgit.
These local timings do not set a portability or performance threshold.

## Synthetic compiler scaling

On Linux with GNU time, keep two plain release binaries at separate paths.
Use the same path twice for a control. Run each size separately.

```sh
for units in 1 25 50 100; do
  python3 -B benchmarks/development/application-checks/scale.py "$BEFORE" "$AFTER" \
    --units "$units" --rounds 6 > "scale-$units.json" || exit 1
done
```

[The driver](scale.py) generates temporary source projects. At 100 units it
builds a tiny constant, 10,000 reachable helper functions plus main,
100,001 lines of arithmetic and function scaffolding, 4,000 branch diamonds,
5,000 shared writes with borrowed inputs and a 1,000-module fan-out including
main. The cases are independent. The tiny control is constant at all sizes.
These are regular synthetic shapes, not estimates of typical project costs.

Each pair reverses the preceding order. Two warmup pairs are excluded
from the samples but included in the byte equality check. Any Core SHA-256
mismatch fails the comparison. JSON lists before then after, with wall
milliseconds including GNU time startup and file output, and peak compiler
RSS in KiB. No guest executes here. Use the
[application checks](#application-acceptance-checks) above for real data,
[guest pairs](../guest-pairs/run.py) for guest execution and the
[editor probes](../../../docs/development/editor.md) for single-function edits.

### Module graph comparison

Select only the graph probes with `--modules N` instead of `--units`.
N counts source modules including main (4 to 2,000), except for the
single-file control. Use the same Linux setup and paired sampling above.

```sh
for n in 250 500 1000 2000; do
  python3 -B benchmarks/development/application-checks/scale.py "$BEFORE" "$AFTER" \
    --modules "$n" --rounds 6 > "modules-$n.json" || exit 1
done
```

| Probe | Shape |
| --- | --- |
| modules | Original fan-out. Main imports N−1 leaves and sums one call to each. |
| imports | Same imports and leaf definitions. Main returns 42, leaving all leaves unreachable from the entry point. |
| monolith | One file with N−1 local functions. Main sums one call to each. |
| tree | Binary tree of N modules with at most two imports per node. Each function adds its own constant to its children’s results. |
| shared | Main sums N−2 leaf calls. Each leaf also calls the same zero-valued function in a common dependency. |
| extensions | Same imports and constant main as imports. Each leaf defines its own Counter type and read method. Its value function constructs a Counter and calls read. |

The four summing probes compute (N−1)(N−2)/2. The driver checks byte
equality across compilers for each case, without executing this result.
Compare imports with modules to include the cost of reachable code and
a growing main body. Compare imports with extensions for extra type
and method work. Neither comparison isolates resolver time by itself.

### Local scale comparison

Linux x86-64 release builds from dcdf2028 and 31f6b8fe, four measured
pairs per size after two warmups. Each cell is before → after. Peak RSS
uses the full size. All artifact hashes matched.

| Shape | 50 units ms | 100 units ms | 100 units KiB |
| --- | --- | --- | --- |
| Tiny | 3.89 → 3.98 | 5.12 → 4.88 | 13504 → 13184 |
| Functions | 146.87 → 148.00 | 308.78 → 331.74 | 120824 → 118456 |
| Lines | 571.94 → 579.63 | 1154.97 → 1159.72 | 224720 → 209404 |
| Branches | 67.68 → 55.00 | 152.21 → 127.79 | 70492 → 56128 |
| Loans | 59.84 → 56.53 | 129.85 → 122.56 | 47336 → 45160 |
| Modules | 35.13 → 34.93 | 88.03 → 86.88 | 34280 → 30924 |

Treat small timing differences cautiously. Direct process timings without
GNU time for 16 repetitions at full size gave 330.14 → 339.46 ms for
functions and 1135.07 → 1113.31 ms for lines. A separate 32-run function
comparison in alternating order gave 287.19 ms initially, 287.19 ms before
early syntax release and 285.31 ms after it. The slowdown was inconsistent.
Memory savings were repeatable. Doubling module fan-out took more than
twice the time on both builds. This fixture also doubles the work in main.

The [edit matrix](../../optimizer/edit_matrix.py) with disk cache, case
`end`, 12 changes and one edit per build measured 5.08 → 4.94 ms for
10 functions and 7.77 → 7.84 ms for 100. Neither shows a large change.
See the [build comparison](../../../docs/compiler/verification.md#release-build-measurements-from-dcdf2028)
for application CPU and memory measurements by pass.

#### Module scaling results against 179c521b

Linux x86-64, GNU time and plain release builds, two warmup pairs then
eight measured pairs in alternating order. These are local medians.
The time columns show before → after in ms. The last column is maximum
resident memory per process at N=2,000, median in KiB.

| Shape | 500 | 1,000 | 2,000 | RSS |
| --- | --- | --- | --- | --- |
| modules | 33.44 → 27.01 | 82.58 → 52.00 | 226.61 → 104.27 | 75100 → 36142 |
| imports | 23.16 → 22.14 | 45.96 → 41.54 | 97.23 → 82.59 | 29428 → 29364 |
| monolith | 17.14 → 11.94 | 42.86 → 21.53 | 122.88 → 40.91 | 65810 → 27088 |
| tree | 30.06 → 26.49 | 65.07 → 52.90 | 143.43 → 103.30 | 33496 → 33608 |
| shared | 42.63 → 35.24 | 103.73 → 64.99 | 333.07 → 169.38 | 80676 → 38576 |
| extensions | 46.61 → 45.01 | 105.43 → 92.77 | 273.00 → 201.48 | 60292 → 60188 |

All 24 comparisons, including N=10, preserved artifact hashes. At N=10
the monolith and extensions cases changed from 4.17 to 4.23 and 4.76 to
4.88 ms respectively. Do not infer a general small-project speedup.
The shared graph still grew by 2.61 times from 1,000 to 2,000 on this run.
The fixed-body imports control isolates module work better than the original
fan-out. Its timing still includes parsing, checking and publication.

Separate instrumented builds at N=2,000 showed 4,014,000 → 16,000 IR
verification allocation requests for modules. Ordinary scalar captures had
searched later instructions for exemptions from diagnostics that could never
apply. Skipping boundary storage without loan metadata also reduced cumulative
ownership allocation bytes from 54,152,706 to 5,764,804. Neither change
depends on module count. The monolith reproduces the same issue. Semantic
analysis on extensions measured 107.0 → 49.4 ms with counters enabled.
These timings include instrumentation overhead.

On the three application checks above, 24 measured fresh CLI builds per
revision gave Mini 21.83 → 21.31 ms, Art 15.26 → 15.00 ms and Gelgit
35.67 → 35.10 ms. Peak RSS changed by at most 4 KiB. These differences are
small. See the [next experiments](../../../docs/roadmap.md#compiler-scaling-experiments).

With the starting order reversed over 16 measured pairs, modules at 2,000
took 297.79 → 146.02 ms and shared took 571.38 → 248.32 ms. The absolute
times varied considerably. At 10 units over 32 reversed pairs, modules
took 4.77 → 4.78 ms and monolith 4.46 → 4.64 ms. The small monolith
warrants further sampling. These observations do not establish linear
scaling. At 10 and 100 units all six controls returned their expected i32
on source execution, Core Wasmi, Core Wasmtime and Component Wasmtime.

### Fixed-body dependency and loan probes

Use separate plain release CLIs as above. Each command generates temporary
sources, measures elapsed time and peak RSS and requires equal Core hashes.
Run the following from the repository root.

```sh
python3 -B benchmarks/development/application-checks/scale.py "$BEFORE" "$AFTER" --fan-in 2000 --rounds 6
python3 -B benchmarks/development/application-checks/scale.py "$BEFORE" "$AFTER" --loans 500 --rounds 6
```

The fan-in argument counts all modules (10–4,000). Main calls one hub
function. The hub imports every leaf and consumer, keeping reachability
fixed, but calls only the first consumer. Each consumer makes four calls.
The unique and shared cases use one distinct leaf per consumer or a single
common leaf respectively. The four case imports four adjacent leaves per
consumer. Deep nests unique targets under three extra path components.
All return 42. These comparisons hold main fixed while the hub import
list grows. They measure the compiler, including unreachable function
checks, independently of guest runtime.

On Linux x86-64 against 6fc7b463, the fixed-body shared fixture at 2,000
modules took 104.06 → 92.29 ms and 35,304 → 33,638 KiB in 12 reversed
pairs measured with wait4. The original growing-body shared fixture took
127.66 → 109.00 ms over ten pairs. A separate six-pair GNU time run at
4,000 fixed-body modules measured 272.95 → 252.56 ms and 59,596 → 56,068
KiB. Times were noisy. At 500 modules the four-target case initially
regressed from 44.03 to 60.02 ms, then took 28.07 → 25.57 ms in 32
reversed pairs. At 10 modules all four controls differed by under 0.1 ms
in the repeat. Do not extrapolate a universal slope from these runs.

A separate strace run on each 500-module shape saw 500 source opens on
both revisions. Unique and shared each have 748 imports, four has 1,495.
Deep keeps 748 imports but increases path segments from 997 to 2,491.
The 2,000-module shared case fell from 631,390 to 411,375 resolver allocation
requests. The savings come from sharing Core names and avoiding repeated
provider classification. The existing visited set already prevented
duplicate module reads. A cyclic diamond regression compares cached and
fresh resolution, including alias shadowing and private or missing symbols.

The loans argument selects 8–2,000 straight-line steps. Zero, one, few
and dense keep 0, 1, 4 and up to 64 borrows alive around repeated additions.
Short creates a fresh borrow per call. Readonly forwards one borrowed value.
Heap builds a fresh local containing a string and passes it by ownership on
each step. Every case returns the step count. Avoid large baseline runs on
memory-constrained hosts. The old replay allocated a row per instruction.

The following Linux x86-64 measurements isolate the loan and escape changes
against c2ae967a. Each row uses 1,000 steps, two warmup pairs and eight
measured pairs with alternating order. All Core hashes matched.

| Shape | Median elapsed ms | Median peak RSS KiB |
| --- | --- | --- |
| zero | 10.17 → 10.31 | 15172 → 15300 |
| one | 21.05 → 10.77 | 25064 → 15272 |
| few | 21.96 → 11.22 | 25204 → 15412 |
| dense | 39.47 → 22.64 | 29216 → 15906 |
| short | 60.94 → 32.07 | 48172 → 19116 |
| readonly | 45.77 → 22.04 | 36236 → 17228 |
| heap | 169.99 → 72.59 | 146768 → 24708 |

In 16 reversed pairs timed directly with wait4, median CPU ms changed
from 20.91 to 9.46 for one and 166.66 to 69.92 for heap. The zero control
changed from 9.94 to 10.02. The zero-loan path already skipped the matrix.
In separate instrumented builds, ownership requests for one totaled
15,291,434 → 3,339,662 bytes. The dense control uses a bounded number
of loans. It does not establish the cost for unbounded simultaneous loans.

A separate release IR probe validated repeated captures of one loaded i32.
At 4,000 captures the valid case took 3.30 → 0.14 ms and the invalid case
3.45 → 0.49 ms, preserving one diagnostic per invalid consumption. Medians
cover 20 validations per revision, excluding IR construction and warmup.
At 100 invalid captures the index cost about two extra microseconds. The
64-instruction cutoff is a heuristic. The compiler still checks original
destination patterns and operand ownership for every indexed candidate.

Across both changes versus 6fc7b463, the original 2,000-module shared case
took 177.37 → 148.23 ms over 12 pairs. At 1,000 it took 61.09 → 53.75 ms.
Absolute timings vary with system load. In a reversed 48-sample application
comparison, Mini took 22.48 → 22.55 ms, RGB Art 15.72 → 15.49 ms and
Gelgit 36.36 → 35.98 ms. Peak heap stayed constant in these applications.
At sizes 10 and 100, all eleven probes also produced the expected results
through source execution, Core Wasmi, Core Wasmtime and Component Wasmtime.

### Function count and signature diversity

Use scale.py with `--functions 100`, 1000 or 10000. Scalar additions stay
fixed at 10,000, but calls and the entry body grow. Six balanced release
pairs against a3f33e08 gave these elapsed milliseconds (same / varied).

| Functions | Before | Sparse call tables and signature interning |
|---|---|---|
|100|54.76 / 55.97|53.58 / 53.58|
|1000|125.68 / 125.89|128.77 / 124.36|
|10000|2033.34 / 2046.45|1989.32 / 2009.12|

Bytes matched. At 10k peak RSS stayed near 224,000 KiB. These are mixed
whole-process results. The deterministic change removes two unconditional
per-function table allocations for programs without indirect calls and
indexes distinct signatures above the small linear scan threshold. Pass
order and invalidation are unchanged.

### Disk cache crossover

The body snapshot writer checks the complete size before allocating once.
The format, trusted-directory requirement and invalidation policy stay fixed.
Run `benchmarks/optimizer/edit_matrix.py` with the two release binaries
(`--disk NEW --reference OLD --sizes 10 100 300 --repeat 10`).
Fresh-process medians for editing the last function, in ms, follow.

| Size | Empty before → after | Off | Exact | Changed before → after | Required exact hits |
|---|---|---|---|---|---|
|10|4.29 → 4.36|3.95|3.21|4.34 → 4.33|33%|
|100|8.27 → 7.87|6.52|4.54|7.64 → 7.52|34%|
|300|20.51 → 19.78|15.79|9.24|19.64 → 20.25|41%|

For exact < off < changed, estimate (changed − off) / (changed − exact)
from unrounded candidate medians. This models a mix of two events, excluding
first use. At 300 the candidate median RSS was 19,914 / 11,538 / 20,052 KiB
(off / exact / changed). These process measurements include filesystem and
startup costs. They do not isolate digest or serialization time. Keep caching
explicit. Continuous edits can cost more than rebuilding.

### Lowering peak and execution controls

When installing a terminator, release spare instruction capacity if at
least two slots are unused. No operands, spans or declarations are removed.
Massif 3.22 (`--time-unit=B --peak-inaccuracy=0.1`) reported the following
useful heap bytes at the recorded peak, with and without this change.
Separate uninstrumented release process pairs compare the complete series
against a3f33e08 (median elapsed ms and peak RSS in KiB).

| Build | Heap before → after | Elapsed before → after | RSS before → after |
|---|---|---|---|
| Mini VM | 4,068,675 → 3,624,261 | 22.18 → 21.03 | 18,304 → 18,240 |
| RGB Studio art | 3,411,940 → 3,012,820 | 15.70 → 15.43 | 18,176 → 18,176 |
| Gelgit V2 game | 9,970,169 → 8,651,129 | 35.86 → 33.36 | 24,260 → 23,364 |

Core builds used default options for Mini VM and stripped libraries for
the two local applications. Bytes matched. Shrinking can cost a reallocation.
The isolated Mini VM pair moved from 22.90 to 23.80 ms, so the memory
improvement is stronger evidence than timing on that control.

On the identical stripped RGB art library, call `mix(7)` once and feed its
result back through 100,000 host calls. All nine runs per engine ended at
signed i32 −535598383. Median milliseconds per stage follow.

| Engine | Engine + module | Instance + lookup | First | Remaining 100k |
|---|---|---|---|---|
| Wasmi | 0.419 | 0.085 | 0.053 | 6.69 |
| Wasmtime | 29.39 | 0.035 | 0.012 | 1.27 |
| Chromium | 0.40 | below resolution | 0.10 | 1.70 |

Native runs used fresh processes and typed calls. Chromium used fresh pages
within a single browser, with byte array construction in module time. Timer
resolution was about 0.1 ms and browser caches can persist between pages.
The batch includes the host boundary, guest work and possible tiering.
It does not isolate the cost of an instruction or predict whole-frame time.
No guest rewrite was justified by this comparison.
