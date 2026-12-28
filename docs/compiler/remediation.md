# Memobits remediation and verification record

The baseline is `27dd83e1` on local main. The tracked tree was clean.
No user workspace was removed. After `cargo clean` reclaimed 23 GiB, 72 GiB
were available. Tests and builds run sequentially under one lock with at
least 40 GiB free. This record follows the [verification contract](verification.md)
and [compatibility contract](../compatibility.md). No ABI, language or default
optimization change is assumed. A failed check requires investigation.
Missing hardware or matching failures do not constitute success.

## R0 · Reference and controls

Linux x86-64, four logical AMD Ryzen 9 9950X CPUs, Rust 1.99.0
(`b940084d7`), Cargo 1.99.0, Python 3.12.3, Node 20.20.2. Wasmi 2.0.0
and Wasmtime 38.0.4 use the locked dependencies. CLI defaults use
10,000,000,000 fuel and a 1 MiB guest stack unless overridden by a
fixture. Heap policy follows the individual manifests. Host authority
comes from explicit grants. The portable event examples require compatible
scalar imports, unlike an import-free freestanding Core program.

Inputs are the Git tree of the named revision. SHA-256 of Cargo.lock
is `cb4045e4c55269054adff8023e4d8de419a6d79b4f3908dd9fc548474e51bd60`.
At R0 the digest of the sorted example inventory is
`91e8166352c7c7303b7aaaa66d12d2c84dbc8debf706f18e2af75eaa8e7be633`.

```sh
git ls-files -z examples | sort -z | xargs -0 sha256sum | sha256sum
export CARGO_PROFILE_TEST_DEBUG=0 CARGO_PROFILE_DEV_DEBUG=0
export CARGO_INCREMENTAL=0 CARGO_BUILD_JOBS=3
python3 -B .github/scripts/test_ci_scope.py
FORCE_COMPILER=true GITHUB_OUTPUT=/dev/null python3 -B .github/scripts/ci_scope.py
cargo fmt --all -- --check
cargo check --locked --workspace
cargo clippy --locked --workspace --all-targets -- -D warnings
cargo test --locked --workspace --no-fail-fast
cargo test --locked -p memobits-cli --test fixed_memory_packages extended_fixed_workloads -- --ignored --test-threads=1
cargo build --locked -p memobits-cli -p memobits-runner
bash .github/scripts/cli-smoke.sh debug default
cargo test --locked -p memobits-cli -p memobits-runner --no-default-features --no-fail-fast
cargo test --locked -p memobits-cli --no-default-features --test fixed_memory_packages extended_fixed_workloads -- --ignored --test-threads=1
cargo build --locked -p memobits-cli -p memobits-runner --no-default-features
bash .github/scripts/cli-smoke.sh debug light
cargo build --locked -p memobits-cli -p memobits-runner
```

Each phase uses the above local gate. Smoke checks run the guide from
source, standalone Core and both binaries. The default profile additionally
runs Core on Wasmtime and the Component. The light profile must reject
Components. The extended fixed workload runs separately in both profiles.

Use separate snapshots of `15e3d599`, `f5761c92` and `27dd83e1` at the
same build path. Save each binary before replacing its inputs.
Run [equivalence](tools/equivalence.sh) in an isolated source copy with
no pre-existing `target/equivalence-work`. Inspect individual exits, test
rebuilds and hashes. Check optimized Core separately. Browser tests use
Playwright headless Chromium on loopback, SwiftShader and synthetic media
where requested. This does not exercise physical devices.

```sh
cargo build --locked -p memobits-cli
cargo build --locked --release -p memobits-cli
MBBIN="$baseline" bash docs/compiler/tools/equivalence.sh "$out"
python3 benchmarks/optimizer/projects.py "$baseline" "$candidate"
cargo build --locked -p memobits-cli --bin mb -p memobits-runner --bin mb-runtime --example web_descriptor
web=crates/memobits-runner/web/platform
python3 "$web/build.py" "$web/example" "$work/site"
python3 "$web/build.py" "$web/probe" "$work/probe"
node "$web/verify.cjs" "$work/site" "$work/probe"
python3 crates/memobits-runner/platform/verify.py
```

The shell variables designate absolute paths for the saved CLIs and fresh
output locations. Browser commands need Playwright on Node's module path.

**R0 result.** Workspace 2,900 passed, light 1,607 passed. The single
ignored workload passed separately on both profiles. Guide 425 on each.
All 66 project checks, source runs, tests, builds, repeat comparisons
and artifact runs succeeded. The 132 hashes are the reference.
Single-file syntax passed on 66 projects. Standalone analysis and ownership
each succeeded on five and returned 1 on 61 due to missing project context
(including imports, Core names, generated types and embedded files).
These are recorded as negative controls, not successful checks. All 66
optimized Core binaries matched between `15e3d599` and `27dd83e1`.
The two later reference revisions produced identical CLI bytes within
each profile. Web platform and common native drivers passed on Chromium
161.0.8219.4 and supported native engines. Physical hardware remains unverified.

## R1 · Storage and notebook

The old notebook left a denied slot at "Loading..." and accepted 4,097
UTF-8 bytes. Chromium 161 page and Worker now report "Load failed" and
"Stored note exceeds 4096 bytes", keep failed slots disabled and preserve
the permitted 4,096-byte value across interrupted I/O. Only the allowed
keys were read. The [notebook test](../../crates/memobits-runner/web/platform/notebook.cjs)
and shell checks cover retry, deletion, storage reopen and teardown.
Run the two Web builds and verify command above followed by
`node "$web/shell.cjs" "$work/site"`.

The SQLite fixture returned success for 65,537 bytes before the fix.
`cargo test --locked -p memobits-runner --lib stored_chunk_read_bounds`
now checks up to 2 MiB, malformed rows and rollback with the store reopened.
The existing native size failure is 4 and the Web oversized read remains 3.
Both return empty payloads. No new grants.

With 8,193 numeric keys and 16,384 chunks the [IndexedDB probe](../../crates/memobits-runner/web/platform/storage-scale.cjs)
observed 24,577 keys in one result before the fix. Numeric pages now
contain at most 256 keys and zero chunks. Sparse grants required 33 pages.
The 4,097th allowed entry stops the read and cancellation stops further
pages. Chromium's coarse heap reading stayed at 10,000,000 bytes even in
the control. The key count is measured, a byte saving is unproven.

**R1 local gate.** Workspace 2901 passed, light 1608 passed.
Extended fixed workload and 425 guide tests passed on both profiles.
Formatting, workspace check, Clippy and documentation routing passed.

## R2 · Proof boundaries and edit replay

An injected pass changed a nested nominal definition under an unchanged ID
and reached the next pass in the baseline. The [manual driver](../../crates/memobits-compiler/src/passes.rs)
now shares the planner's full declaration comparison. This regression
injects a bad transformation. No existing production rewrite was observed
changing the layout.

The baseline also successfully built Wasm at `cache/memobits-v1.bodies`
while using that directory for the build cache. A pre-lookup check now
rejects overlapping output sets. The [cache tests](../../crates/memobits-cli/tests/cache_tests.rs)
include warm and cold paths, host and grant changes, corruption, foreign
compiler data and case aliases. The actual volume was Linux case-sensitive.
Neither checksums nor role separation make an untrusted cache safe.

The [editor protocols](../../benchmarks/optimizer/dependencies.md)
separate correctness, timing and the old mixed protocol. Replaying every
revision covers both directions, including the even indices missed by
the old probe. The fixtures compare diagnostics and warnings with fresh
analysis. No nonempty warning was produced by these inputs. Validation
keeps the global type, duplicate path and ownership gates. Alias,
fan-out, nested, cyclic, captured, changed and disappearing edges have
focused tests. Reproduce using the three commands in the protocol notes
and the local gate above.

On both release compiler libraries the updated probe replayed 36 revisions
per project and mode across three projects and three edit modes, including
the failed and repaired revision. All 648 comparisons succeeded. Timing
and historical runs each produced nine scenario groups. The initial
shared-target A/A run was excluded and the candidate compiler crate was
explicitly rebuilt before collecting the matched runs.

**R2 local gate.** Workspace 2909 passed, light 1611 passed.
Extended fixed workload and 425 guide tests passed on both profiles.
Formatting, workspace check, Clippy and documentation routing passed.

## R3 · Fresh compilation

[Paired driver](../../benchmarks/optimizer/paired.py), Linux CPU 2,
release, three excluded warmups per side, alternating order in two
independent series. Run from the repository root with absolute CLI paths.
The old compiler is `15e3d599`, the comparison is `f5761c92`. A clean
rebuild of the old source was byte-identical. The driver compares
artifacts and streams, checks decisions outside timing and runs synthetic
Core outputs. These measurements include GNU time and fresh process startup
with warm system caches. They do not measure guest execution.

```sh
python3 benchmarks/optimizer/paired.py "$OLD" "$NEW" --cpu 2 --mode auto --samples 31 --control "$REBUILT_OLD"
python3 benchmarks/optimizer/paired.py "$OLD" "$NEW" --cpu 2 --samples 10 --project bigint --project no-rule --project rewrite --run-core
```

Bigint also regressed in check (+7.1/+5.8%), plain Core (+4.9/+6.4%)
and Component (+6.2/+5.6%). In separate instrumented builds the ten
post-warmup Bigint trials had identical loan call and allocation counts
(74, 424309). Inclusive loan median grew from 33.86 to 37.51 ms, main
from 54.28 to 58.10 ms. The new baseline comparison ran zero times.
Each probe emitted the same bytes as its uninstrumented counterpart
on Bigint, Guide and Mini Games. Times overlap. Wrapped memcpy/memmove
counts exclude inlined copies.

Disassembly showed calls into tree iterators on empty provenance in
the new build. Restoring just the old ownership entry file in a disposable
build brought Bigint within 0.6% of the reference in both orders. Compiling
only that crate as a single codegen unit also removed the excess (15 samples
per order). Neither experiment changes the shipping build settings or
disables incremental checks.

The isolated empty-union guard recovered most of the loss. Bigint was
still 0.9/1.5% above the historical reference. Reversible loan replay
also removes an entire vector clone per instruction. Tests compare incoming
and outgoing states with cloned snapshots, check loan metadata and self-edge
delivery, and count cloned slots. Assignment and field exchange remain
covered by the CLI loan and record update suites.

Final wall median changes against `15e3d599` (31 samples per order,
old-first/new-first warmups, both orders alternate). CPU medians also fell
in all fourteen comparisons. Median peak RSS changes ranged from −0.83%
to zero. These are host compiler results.

| Project | Original regression | With replay |
|---|---:|---:|
| stock-ledger | +2.28% / +3.55% | -8.26% / -6.61% |
| event-replay | +2.76% / +0.85% | -9.62% / -9.98% |
| nbody | +7.51% / +5.97% | -21.00% / -20.65% |
| bigint | +5.61% / +5.24% | -15.22% / -14.21% |
| mini-games | +2.90% / +5.02% | -13.68% / -13.61% |
| xor-mlp | +3.63% / -0.12% | -9.02% / -8.57% |
| guide | +1.22% / +2.04% | -3.72% / -4.09% |

**R3 local gate.** Workspace 2910 passed, light 1611 passed.
Extended fixed workload and 425 guide tests passed on both profiles.
Formatting, workspace check, Clippy and documentation routing passed.

## R4 · Independent backend verification and edit costs

Compared with `3bff435b`, the backend keeps its own freshly checked
pre-erasure heap facts for emission. No editor or optimizer cache can
supply this proof. The typed view prevents mutation while it is live.
Check ownership independently before erasing function types. Tests compare
complete summaries, error order and cached/uncached bytes and trap spans.
The R3 Bigint probe counted four heap analyses and seven target scans.
The new path saves one analysis including its target discovery. A separate
prototype sharing target lists across validation was discarded. Its 12
samples per order were mixed, including +2.3/+11.1% on Guide. Heap work
was about 1.08 ms of 58.10 ms in that Bigint probe, so per-function
persistence of global heap facts is deferred.

Backend change alone, 31 trials in each order with the R3 driver. Both
wall medians improved for Event Replay, N-body, Bigint, Mini Games and
Guide, by 0.05–2.90%. Stock Ledger was mixed. XOR MLP initially rose
3.98/2.65%, then changed +1.31/−2.45% on repeat. No general speedup
is assumed. Revert the backend and IR changes together if needed.

```sh
cargo build --locked --release -p memobits-compiler --example edit_matrix
cargo build --locked --release -p memobits-cli
taskset -c 2 python3 benchmarks/optimizer/edit_matrix.py "$NEW" --live target/release/examples/edit_matrix --disk target/release/mb --trace --repeat 10
```

Linux, absolute fresh output directory, GNU time and strace. The
[edit driver](../../benchmarks/optimizer/edit_matrix.py) compares IR,
resolution, warnings and editor diagnostics against fresh checks before
timing 10/100/300 named functions. Each pair below shows separate process
medians, three warmups excluded. Recovery splits ten observations into
invalid and repaired revisions. Counts show maximum checked IR bodies
after reuse. The invalid revision did not produce IR.

| 300 functions | Live ms | Fresh ms | Live retained KiB | Structural / ownership checked |
|---|---:|---:|---:|---:|
| early check | 1.91 / 1.89 | 3.95 / 3.87 | 12808.00 / 13140.00 | 1 / 1 |
| middle check | 1.78 / 1.87 | 3.88 / 3.86 | 12764.00 / 12306.00 | 1 / 1 |
| end check | 1.69 / 1.65 | 3.95 / 3.92 | 12472.00 / 12452.00 | 1 / 1 |
| signature check | 2.61 / 2.59 | 3.78 / 3.83 | 13676.00 / 13484.00 | 1 / 1 |
| field check | 2.96 / 2.81 | 4.03 / 3.90 | 13272.00 / 13420.00 | 1 / 1 |
| fanout check | 4.14 / 3.94 | 6.52 / 5.62 | 14440.00 / 14522.00 | 299 / 299 |
| recovery invalid | 4.74 / 4.93 | 3.97 / 3.93 | 14592.00 / 14644.00 | – / – |
| recovery repaired | 4.02 / 4.01 | 3.88 / 3.86 | 14592.00 / 14644.00 | 300 / 300 |
| closure check | 2.31 / 2.31 | 4.13 / 4.04 | 13252.00 / 13244.00 | 1 / 1 |
| generic check | 2.36 / 2.32 | 4.01 / 4.03 | 13640.00 / 13572.00 | 1 / 1 |
| resource check | 2.25 / 2.15 | 4.18 / 3.99 | 12932.00 / 12944.00 | 1 / 1 |
| shift check | 4.38 / 4.36 | 3.89 / 3.91 | 14880.00 / 14708.00 | 300 / 300 |
| all check | 2.99 / 3.00 | 3.94 / 3.92 | 13568.00 / 13540.00 | 299 / 299 |
| exact check | 0.54 / 0.65 | 3.89 / 4.30 | 12064.00 / 12088.00 | 0 / 0 |

**Disk cache.** At 300 functions, editing the last helper cost 18.95 ms
off, 23.55 ms empty, 9.07 ms exact (unchanged source) and 22.13 ms
on successive changes. One edit every four builds split into 8.99 ms
hits and 22.21 ms changes. Peak RSS medians were 20360 KiB off,
12166 exact and 20744 on successive edits. A separate traced edit read
125843 bytes from the cache and wrote 1654664 bytes to a temporary
cache file plus 1528789 Wasm bytes despite 2392 rule hits and eight
misses. These count system calls on fixture files, not physical I/O.
The instrumented 100-function edit included 0.72 ms in lowering and
0.73 ms in commit, versus 0.022 ms computing the revision key.

Suppressing optional persisted plans in a disposable build gave 22.82
versus 22.81 ms on that 300-function end edit (16 trials), 24.52 versus
26.93 ms changing all helpers. At 100 functions the resource edit RSS
rose from 14802 to 14912 KiB. Keep the existing opt-in exact-hit guidance
and budgets. No blanket bypass. Shift and invalid recovery pay for
revalidation. Neither path is allowed to reuse stale results.

**R4 local gate.** Workspace 2913 passed, light 1611 passed.
Extended fixed workload and 425 guide tests passed on both profiles.
Formatting, workspace check, Clippy and documentation routing passed.

## R5 · Owners and publication recovery

Against `c6c88d02`, the [publication contract](../language/artifact-header.md)
now describes staged sets, exclusive access, recovery paths and cleanup
failures. Injected failures at four staged creations and eight renames
preserved the original bytes. A second fault during rollback preserved
the unrecovered backup and reported both errors. Cached format switches
protect edited companions. The Web builder stages a complete directory.
Five builder checks passed, including copy failure.

The ABI and transport checks cover independent payload and capacity
bounds, untouched caller cells, exact release order on malformed UTF-8,
owned results across source and packaged execution, and Component
post-return rejection. The retained-string negative control previously
matched a generic panic. Adding the engine name broke that assertion.
It now checks allocation failure RE007 on each enabled engine. Trapped
instances are discarded. No wire version, allocator provenance guarantee
or supported package loan shape changed.

```sh
cargo test --locked -p memobits-package-abi
cargo test --locked -p memobits-runtime transfer
cargo test --locked -p memobits-cli --bin mb publication_faults_preserve_previous_set
cargo test --locked -p memobits-cli --test publication --test package_rollback --test fixed_memory_packages --test fw07_memory_stability
cargo build --locked -p memobits-cli --bin mb -p memobits-runner --bin mb-runtime --example web_descriptor
python3 crates/memobits-runner/web/platform/builder_test.py
```

**R5 local gate.** Workspace 2921 passed, light 1616 passed.
Extended fixed workload and 425 guide tests passed on both profiles.
Formatting, workspace check, Clippy and documentation routing passed.

## R6 · Host lifecycle

Baseline `48c6b8ec`. Use the [local matrix](tools/host-matrix.sh) on Linux
with GNU timeout, Node, Playwright Chromium, Xvfb and Python. Set NODE_PATH
to the installed node_modules directory. OUT must be a new absolute path
under an existing directory. Run the native workspace tests separately.
The matrix records each status, the individual logs and artifact hashes.

```sh
cargo build --locked -p memobits-cli --bin mb -p memobits-runner --bin mb-runtime --example web_descriptor
bash docs/compiler/tools/host-matrix.sh "$PWD" "$PWD/target/debug" "$OUT"
```

All 50 commands succeeded with Chromium 161.0.8219.4. The
[portable checks](../../crates/memobits-runner/platform/README.md)
compare common Core files across Wasmi, Wasmtime, page and Worker.
The Worker probe counted five starts and five termination calls across
normal disposal, trap, timeout, abort and late delivery. Its guest had
17 pages. This does not measure browser garbage collection.
The Web-only large stream delivered 104857600 bytes with a 65536-byte
maximum guest chunk. Native grants and stream limits are unchanged.
Loopback tests cover cancellation, denied commands, backpressure, timeout
and shutdown. Graphics, media, authentication and picker fixtures do
not certify physical hardware. Real device checks remain manual.

**R6 local gate.** Workspace 2925 passed, light 1620 passed.
Extended fixed workload and 425 guide tests passed on both profiles.
Formatting, workspace check, Clippy and documentation routing passed.

## R7 · Public surface and bounded editor work

The rendered help assertion failed on `a5632923`. The CLI now spells out
Core execution, grants and engine choices. The known-limits suite pins
F04, F38, F39, F40 and BE005. At R7, direct temporary concatenations
in a tuple hit TE017 before transport. Binding both owned strings first
reached LE900. [V2](../development/owners.md) later added transfer for
both cases while retaining partial-move diagnostics.

Follow [LSP burst profiling](../language/lsp.md#burst-profiling-on-linux).
Matched release binaries returned identical diagnostics for seven snapshots
including three repairs. The 300-function, three-version burst issued 72
requests. Sampled process peaks include the reader and support threads.
Only four asynchronous handlers can be active. The queue admits up to
16 frames and 64 MiB of encoded bodies plus one reader frame. This is
not a bound on process RSS. Requests behind unread input can wait.

| Burst | Peak threads before / after | Resident high water KiB | Version 3 published ms from launch |
|---|---:|---:|---:|
| No cancellations | 49 / 8 | 114708 / 32404 | 163 / 287 |
| Cancel every fourth | 41 / 9 | 93988 / 34908 | 80 / 161 |

These are individual bursts. Lower peak memory trades off publication
latency under saturation. Ten-function cold-open medians (10 opens)
were 1.041 / 1.002 ms. Small ownership serial edits (30 edits) measured
0.932 / 0.905 ms median but 1.191 / 1.451 ms p95. Keep inventory checks
and track tails separately. To roll back the window, revert the LSP
implementation and corresponding tests together.

```sh
cargo test --locked -p memobits-cli --test host_selection --test known_limits --test lsp
cargo test --locked -p memobits-cli --bin mb lsp::
python3 docs/compiler/refactor/semantic-latency.py "$MB" --sizes 10 100 300 --opens 10 --edits 30
```

**R7 local gate.** Workspace 2934 passed, light 1629 passed.
Extended fixed workload and 425 guide tests passed on both profiles.
Formatting, workspace check, Clippy and documentation routing passed.

## R8 · Guest policy and capacity decisions

On `f689f1d5`, all 101 release and guest commands passed. Diagnostic
policy switches and heap exports were built in separate disposable
sources. The endpoints of the policy experiment matched ordinary
binaries. The [release workloads](../../benchmarks/optimizer/release.md)
use distinct setup and execution measurements. Below are median warm
nanoseconds per call, before / after, with three warmups, 21 native
samples and 11 Chromium samples. Hot compares profile use with the
ordinary optimized build.

| Workload | Wasmi | Wasmtime | Chromium page | Chromium Worker |
|---|---:|---:|---:|---:|
| Dense switch | 30398 / 34134 | 14948 / 14828 | 4346 / 4761 | 4346 / 4761 |
| Async | 7091893 / 7040485 | 2853483 / 2896403 | 918750 / 968750 | 943750 / 1012500 |
| Hot | 24266 / 20769 | 1162 / 1162 | 1685 / 1563 | 1514 / 1514 |

Dispatch alone reproduced the dense page change (4346 / 4834) and
async page change (918750 / 975000). Reversing order reversed the
difference. Identical page controls were flat. Fallthrough, descriptor
and IR controls did not reproduce those two losses. Do not promote
the opt-in policy to the default. Profile training also costs a separate
process. The Wasmi gain did not transfer to the Worker.

For a growable 8192-element u32 cycle, the [queue comparison](../../benchmarks/queue-compare.mjs)
gave these Chromium medians (11 samples). A separate scanner counted
Wasm memory.copy bytes. It excludes scalar writes, fills and manual
loops. Retained blocks include headers. Live counts are post-call,
not peak. All 16 instrumented cases ended with zero live blocks.

| Implementation | ms | Bulk bytes | Retained blocks | Retained bytes | Pages |
|---|---:|---:|---:|---:|---:|
| Core | 8.6 | 1208509528 | 11 | 99440 | 18 |
| Ring | 0.7 | 1114192 | 14 | 131176 | 19 |
| Two stacks | 1.1 | 1525912 | 12 | 148600 | 19 |
| Segments | 1.2 | 6808756 | 261 | 72976 | 18 |

In the 20000-element fixture, Core and stacks fit five heap pages.
The ring needed seven. Segments fit five with explicit sizing but failed
automatic sizing, as did the ring. Keep current representations and
explicit capacity guidance. No new fallback or allocator guarantee.
The release suite also checked numeric and generated differential cases,
async cancellation and polling, portable collections and UTF boundaries.
All seven [Unicode inputs](../../crates/memobits-core/unicode/README.md)
matched pinned digests. Full conformance covered 400680 normalization
assertions and 1391 cluster spans, separately from offline package tests.

**R8 local gate.** Workspace 2934 passed, light 1629 passed.
Extended fixed workload and 425 guide tests passed on both profiles.
Formatting, workspace check, Clippy and documentation routing passed.

## R9 · Integrated verification

Compared `27dd83e1` with the final release CLI built from `4648d885`.
The only subsequent source edits concern test tools. The R0 isolated
corpus replay had zero file differences, including the expected 61
single-file analysis refusals and 61 ownership refusals. The test-build
failure file was empty. All 132 application and test hashes matched.
The SHA-256 of the sorted equivalence hash file was
`d082e24bee795dd053665b5237ba85b81c362bd6892b4dcc1a1b5a8eddfc500b`.
The optimizer project comparator reported 66 unchanged Core files.
A separate replay built each example with and without optimization,
required identical bytes per mode across revisions, and compared successful
stdout and stderr across revisions and both Core engines (132 cases,
528 executions). Matching bytes alone would not test those runs.

### Final host compiler comparison

Use the R3 driver with `--mode auto --mode core --samples 31 --warmups 3
--cpu 2 --run-core`. The two entries in each cell use opposite starting
orders. Smaller wall medians coexist with worse p95 in some individual
series. Peak RSS median movement was within one percent. A matched debug
check (10 trials per order) reduced wall medians by 29–30% on Bigint,
35–36% on N-body and 16–17% on Stock Ledger.

| Project | Mode | Wall median change | Wall p95 ms (old → final) | CPU median change | Peak RSS median change |
|---|---|---:|---:|---:|---:|
| stock-ledger | auto | -8.9% / -9.0% | 23.25 → 27.04 / 18.53 → 18.15 | -10.2% / -9.8% | -0.8% / -0.8% |
| stock-ledger | core | -7.7% / -7.6% | 19.80 → 18.95 / 20.53 → 19.84 | -8.9% / -9.3% | +0.0% / +0.8% |
| event-replay | auto | -10.3% / -9.7% | 23.95 → 21.61 / 26.52 → 22.68 | -11.5% / -10.6% | -0.8% / +0.0% |
| event-replay | core | -11.2% / -10.6% | 20.80 → 19.50 / 20.23 → 18.58 | -12.8% / -11.8% | +0.0% / +0.0% |
| nbody | auto | -25.5% / -25.9% | 49.56 → 35.75 / 48.82 → 36.06 | -26.1% / -26.7% | +0.1% / +0.4% |
| nbody | core | -25.6% / -25.7% | 49.46 → 38.57 / 48.29 → 36.81 | -26.3% / -26.9% | +0.7% / +0.0% |
| bigint | auto | -20.2% / -20.1% | 59.24 → 47.36 / 59.95 → 55.45 | -21.2% / -20.5% | +0.0% / +0.0% |
| bigint | core | -19.7% / -20.6% | 60.01 → 48.55 / 65.26 → 53.39 | -20.5% / -20.6% | +0.0% / +0.0% |
| mini-games | auto | -17.3% / -17.1% | 259.42 → 210.71 / 255.78 → 219.06 | -17.7% / -17.2% | -0.0% / +0.0% |
| mini-games | core | -17.8% / -17.0% | 397.89 → 266.86 / 256.70 → 206.87 | -18.0% / -16.9% | +0.0% / +0.4% |
| xor-mlp | auto | -9.0% / -9.4% | 12.86 → 13.38 / 14.11 → 13.41 | -10.7% / -10.0% | +0.0% / +0.0% |
| xor-mlp | core | -10.4% / -7.3% | 13.73 → 13.04 / 12.51 → 12.25 | -10.8% / -8.2% | +0.8% / +0.8% |
| guide | auto | -5.8% / -6.2% | 27.03 → 23.99 / 26.66 → 24.64 | -5.6% / -5.9% | -0.0% / -0.0% |
| guide | core | -3.8% / -3.1% | 27.59 → 24.74 / 21.65 → 21.71 | -3.8% / -2.4% | +0.7% / -0.0% |

### Evidence and rollback

The delivery archive includes the raw series outside Git. Each phase
directory contains the local gate output. Its commit file identifies the
candidate, including R9, whose parent is R8. To roll back a phase, review
later dependencies and revert the affected commits newest first.
Re-run the corresponding negative controls and both feature profiles.
The responsible area identifies the maintenance boundary.

| Phase | Base → candidate | Responsible area | Additional archive paths |
|---|---|---|---|
| R0 | 27dd83e1 → 91dc7bcf | Verification | binaries, eq0-inventory, eq0/wasm.sha256 |
| R1 | 91dc7bcf → acd99f87 | Platform storage | red-nb, red-scale, red-sqlite, r1log |
| R2 | acd99f87 → 1d3cada8 | Passes and build cache | red-cache, red-pipeline, matched-* |
| R3 | 1d3cada8 → 3bff435b | Ownership | samples/r3*, diagnostic/ |
| R4 | 3bff435b → c6c88d02 | IR and backend | samples/r4*, matrix*/, ablation/, edits/ |
| R5 | c6c88d02 → 48c6b8ec | Publication and runtime | r5-second |
| R6 | 48c6b8ec → a5632923 | Host lifecycle | r6-hosts/ |
| R7 | a5632923 → f689f1d5 | CLI and editor | ed-*, r7-second |
| R8 | f689f1d5 → 4648d885 | Core and optimizer | guest/, r8-evidence/, ucd-verified |
| R9 | 4648d885 → R9/commit | Integration | eq9/, r9-corpus, samples/r9*, r9-hosts/, r9-recheck/ |

Rust files under crate src directories excluding tests directories and
tests.rs grew from 131036 to 131876 lines (5004512 to 5033720 bytes).
This includes inline and named test modules. It is an upper bound on
production source volume. No dependency manifest changed. No comparative
clean Cargo build cost, universal instruction counts or peak guest live-byte
measurement is claimed. Linux results do not certify other native targets.
Physical peripherals, real GPU adapters and remote CI remain unverified.

### Extended browser replay

The [host matrix](tools/host-matrix.sh) now includes seven additional
commands for list transfer, record projections with fixed and growable
allocation, fresh save/restore and private nested owners. Chromium page
and Worker each ran 4096 nested rounds with 49153 port calls. Both nested
instances stayed at 19 pages. The browser used software graphics, fake
media devices, virtual authentication and picker fixtures, with Xvfb
for the display-dependent checks.

The first run timed out waiting for playback event 40/3. The fixture
held the recorder paused after its first blob, so waiting could not
accumulate more audio. The precise browser failure was not observable
in the old test. The test now gathers five chunks before the paused-stop
check and reports error events and buffer state immediately. It retains
the original timeout, wrong-sequence rejection and cleanup checks. Three
standalone repetitions passed, then all 57 commands passed together.

**R9 local gate.** Workspace 2934 passed, light 1629 passed.
Extended fixed workload and 425 guide tests passed on both profiles.
Formatting, workspace check, Clippy and documentation routing passed.
