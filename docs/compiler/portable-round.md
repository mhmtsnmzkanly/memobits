# Portable workload and host measurements

This report preserves historical measurements. For current support use the
[Core inventory](core.md), [host contracts](embedded-hosts.md) and
[storage measurements](refactor/README.md#storage). Core operations stay independent
of platform services. Programs need matching imports and explicit grants
when moving the same Wasm artifact between hosts.

## Method

Run from the repository root with Node 20+, Git, tar, Chromium and a CLI
built with Wasmtime support. The output directory contains executable artifacts
and raw observations.

```sh
BASE_MB=/path/to/baseline/mb
FINAL_MB=/path/to/candidate/mb
OUT=$(mktemp -d)
node benchmarks/portable-round.mjs "$BASE_MB" "$FINAL_MB" "$OUT/portable"
node benchmarks/allocator-paths.mjs "$BASE_MB" "$FINAL_MB" > "$OUT/allocator.jsonl"
node benchmarks/allocator-fragmentation.mjs "$BASE_MB" "$FINAL_MB" > "$OUT/fragmentation.jsonl"
python3 benchmarks/queue-prototype-fit.py "$FINAL_MB" > "$OUT/queue-fit.txt"
python3 benchmarks/portable-report.py "$OUT/portable/results.json"
```

The workload source is extracted from commit `738b9f32` for both compilers.
The reading parser, stock ledger and event replay are unchanged. A* has a
small entry wrapper that maps the expected path cost of 12 to 42 and reports
failure otherwise. The algorithm and grid modules are unchanged. Manifests
select fixed or growable allocation. Fixed heap page settings match the
original manifests, including the compiler default when unspecified.

Each Core artifact is built once with `--core --strip`. Wasmi and Wasmtime
run the same file. Chromium receives the same bytes and checks SHA-256 in
both the page and a real dedicated Worker before compiling and running.
Node checks the file hash before handing it to Chromium. Component builds
are separate and run through Wasmtime. Source runs include compilation.
All runs check the result. Browser capability checks additionally exercise
a console-importing module with missing imports and an explicitly provided
callback. This callback is a test fixture and grants no ambient authority.

CLI runtime samples include process startup, engine initialization and
compilation. Browser samples time only the exported call on fresh instances
of an already compiled module. These timings are not directly comparable.
Each has five samples; browser runs discard one warmup. Build times are
single observations. Pages and reservation counters are obtained in a
separate instrumented instance. A missing helper signature produces null
counters with a diagnostic, since the signature heuristic cannot establish
a count. Reservation calls and requested bytes describe helper invocations
and requested sizes, including failed requests, and do not measure live
bytes, copies or host allocations. Page counts describe linear memory after
execution, including stack and static regions.

The allocator probe uses 2,049 32-byte records of reserved capacity to
cross the 65,536-byte payload threshold. It tests tail growth, growth with
a live intervening List, refusal and recovery, and repeated shrink and
release. Fixed failure requests exceed the eight-page heap budget. Growable
failure uses an overflowing request. Only one element is populated, so these
measurements characterize allocation paths and do not measure copying a
fully initialized buffer. Each sample starts with a fresh instance. Counts
are obtained from a separate instrumented instance.

## Host contract and limits

The existing CLI tests in [host_selection.rs](../../crates/memobits-cli/tests/host_selection.rs)
exercise required grants, optional denial, source and standalone artifacts,
and Component execution when enabled. The focused runs passed 26 host-selection
tests and 20 [host capability tests](../../crates/memobits-cli/tests/host_capability_cli.rs). Required declarations do not grant
permission. Optional console operations return a permission error without
touching buffers when denied. A Core module with imports requires a matching
host implementation; standard browser and Worker WebAssembly APIs reject
missing imports. The probe supplies only the named console function when
testing an explicit grant. Component execution uses the separate Component
contract and is not supported by the browser probe.

Future hosts need explicit adapters for versioned imports, permission
queries, error codes and resource limits. Browser and Worker execution
requires import binding, an execution budget or termination strategy, and
memory limits enforced by the embedding. Web Workers have separate execution
contexts and need explicit message transfer. Game hosts additionally need a
frame budget, lifecycle and input/output contracts. Core modules do not
provide a portable scheduler, shared state, rendering, networking or
filesystem access by themselves. The tests establish execution of pure
workloads and basic import binding, and do not establish those production
host contracts. No new host implementation is supplied.

## Measurement conditions

The final run used CPU affinity 3 and nice level 5 on Linux with Node 20.20.2
and headless Chromium 159. A low-priority Cargo validation ran in the
background. These are observational timings. Startup dominates CLI runs,
and browser calls often approach the timer resolution. The measured
artifact sizes match between compilers for all workloads. Browser and
Worker hashes matched the Core artifacts, and both rejected missing
console imports and accepted the explicit callback. The original raw
observations and artifacts were saved in `mb-round-portable-final`.

## Measurement tables

Each slash separates baseline and candidate. Build and CLI times are in
milliseconds. Browser call times are in microseconds and may approach
timer resolution. The dash denotes an unrecognized reservation helper.

- baseline compiler SHA-256 `ba64ea6509ae1f693a39c5169c5f51d64d055752f11a9b05c9da2e65f2eb9b12`
- final compiler SHA-256 `75ebb375c05624c681fcce4392fb97da0dbaab62d5e61d295d7fcdcf6234d9cc`

| Workload / allocator | Core bytes | Build ms | Pages | Reservations | Wasmi ms | Wasmtime ms | Page µs | Worker µs |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| reading-parser fixed | 6931 / 6931 | 93.0 / 88.3 | 17 / 17 | — / — | 20.5 / 23.6 | 113.5 / 114.7 | 10.0 / 0 | 5.0 / 5.0 |
| reading-parser growable | 6930 / 6930 | 95.2 / 135.4 | 17 / 17 | — / — | 25.5 / 24.2 | 139.6 / 143.0 | 5.0 / 10.0 | 10.0 / 5.0 |
| stock-ledger fixed | 7997 / 7997 | 356.7 / 118.8 | 18 / 18 | 2 / 2 | 23.3 / 24.0 | 246.3 / 230.9 | 10.0 / 15.0 | 15.0 / 10.0 |
| stock-ledger growable | 8023 / 8023 | 99.4 / 162.3 | 17 / 17 | 2 / 2 | 22.9 / 20.1 | 255.7 / 226.4 | 10.0 / 5.0 | 10.0 / 10.0 |
| event-replay fixed | 8195 / 8195 | 312.0 / 121.0 | 19 / 19 | 5 / 5 | 23.9 / 21.6 | 331.6 / 334.2 | 10.0 / 10.0 | 15.0 / 10.0 |
| event-replay growable | 8221 / 8221 | 582.8 / 341.1 | 17 / 17 | 5 / 5 | 25.9 / 21.3 | 420.0 / 320.8 | 5.0 / 10.0 | 10.0 / 15.0 |
| astar fixed | 6386 / 6386 | 553.0 / 413.9 | 17 / 17 | — / — | 22.3 / 23.5 | 300.4 / 356.3 | 15.0 / 10.0 | 15.0 / 10.0 |
| astar growable | 6385 / 6385 | 386.8 / 325.4 | 17 / 17 | — / — | 24.1 / 23.9 | 324.8 / 112.9 | 10.0 / 15.0 | 15.0 / 10.0 |

| Workload / allocator | Component bytes | Component build ms | Component run ms | Source run ms |
|---|---:|---:|---:|---:|
| reading-parser fixed | 7754 / 7754 | 100.5 / 93.3 | 113.2 / 112.1 | 91.8 / 89.4 |
| reading-parser growable | 7753 / 7753 | 105.3 / 456.0 | 119.7 / 299.0 | 94.4 / 118.5 |
| stock-ledger fixed | 11509 / 11509 | 208.7 / 233.3 | 155.0 / 213.0 | 217.4 / 157.1 |
| stock-ledger growable | 11535 / 11535 | 109.2 / 379.9 | 199.4 / 368.9 | 100.1 / 106.1 |
| event-replay fixed | 11660 / 11660 | 314.1 / 239.4 | 332.0 / 293.8 | 297.6 / 297.8 |
| event-replay growable | 11686 / 11686 | 384.3 / 316.0 | 446.6 / 359.2 | 310.2 / 379.1 |
| astar fixed | 10254 / 10254 | 574.3 / 488.5 | 121.2 / 369.5 | 355.4 / 330.1 |
| astar growable | 10253 / 10253 | 383.2 / 540.6 | 254.4 / 124.9 | 470.5 / 310.1 |

## Allocator and sizing evidence

The allocator probe results are in `mb-round-allocator-final.jsonl`.
Failure cases force a subsequent growth beyond the previous capacity and
check retained values. The fixed policy refuses a budget-exceeding request.
The growable policy rejects an overflowing request. Tail and blocker paths
are structured to exercise different allocation positions. Reservation
counts alone cannot prove whether a resize happened in place or establish
the amount copied. Reuse repeats shrink and release in one instance.


| Policy / path | Bytes | Pages | Calls | Requested bytes | Median call ms |
|---|---:|---:|---:|---:|---:|
| fixed tail | 2489 / 2489 | 25 / 25 | 1 / 1 | 65568 / 65568 | 0.0053 / 0.0048 |
| fixed blocker | 2887 / 2887 | 25 / 25 | 3 / 3 | 196680 / 196680 | 0.0088 / 0.0093 |
| fixed failure | 2647 / 2647 | 25 / 25 | 2 / 2 | 3265600 / 3265600 | 0.0047 / 0.0049 |
| fixed reuse | 2400 / 2400 | 25 / 25 | 16 / 16 | 524800 / 524800 | 0.0089 / 0.0093 |
| fixed owner-failure | 3243 / 3243 | 25 / 25 | 2 / 2 | 12098328 / 12098328 | 0.0034 / 0.0034 |
| growable tail | 2515 / 2515 | 20 / 20 | 2 / 2 | 196672 / 196672 | 0.0099 / 0.0103 |
| growable blocker | 2913 / 2913 | 20 / 20 | 3 / 3 | 196680 / 196680 | 0.0098 / 0.0097 |
| growable failure | 2671 / 2671 | 18 / 18 | 1 / 1 | 65568 / 65568 | 0.0070 / 0.0066 |
| growable reuse | 2426 / 2426 | 18 / 18 | 16 / 16 | 524800 / 524800 | 0.0088 / 0.0086 |
| growable owner-failure | 3267 / 3267 | 18 / 18 | 1 / 1 | 98316 / 98316 | 0.0037 / 0.0036 |

The allocator table uses baseline / candidate pairs. Times cover the whole
guest call, including its one iteration, except reuse which runs eight.

The 20,000-element live-owner fit check on the candidate compiler reported
minimum fixed heaps of 5 pages for Core Queue, 7 for the ring prototype,
5 for stacks and 5 for segments. Automatic sizing passed for Core and stacks
and exhausted the heap for ring and segments. All four passed fixed-heap
refusal and FIFO checks. This workload keeps two additional Lists and an
IntSet alive. The segmented result is indirect sizing evidence for this
specific workload, and the estimator does not account for all indirect
requests. Raw output is in `mb-round-queue-fit-final.txt`.

Run `node benchmarks/allocator-fragmentation.mjs BASE_MB FINAL_MB` to
check repeated oversized refusal, retained contents and subsequent growth.
The probe reports the first refusal stage and iteration, or no refusal
within 1,024 iterations. It compares plain and instrumented results.

The stress probe checks an expected oversized refusal on every completed
iteration, followed by a capacity-increasing retry. A separate growth refusal
checks retained contents before reporting its iteration. The iteration cap
keeps requested-byte totals within the 32-bit counter range. Initial
allocation refusal is reported separately.

Both compilers completed 1,024 stress iterations with 1,024 expected oversized
refusals and 1,024 successful growths. Each reported 2,048 reservation calls
and 3,343,974,400 requested bytes. No unexpected growth refusal was observed,
so the growth-refusal integrity branch was not exercised in this run.
Raw output is in `mb-round-fragmentation-final.jsonl`.

## Related research and decisions

| Package | Findings and validation | Open work |
| --- | --- | --- |
| A · Allocation | [Dense storage research](dense-storage-research.md) covers private ring ownership, failure and reuse tests, plus bounded direct-call capacity estimation. | The ring remains experimental. Replacing Queue or introducing compiler-owned dense descriptors needs a design decision and production safety and performance gates. Automatic sizing remains a heuristic and excludes loop-driven Segments requests. |
| B · Language consistency | Borrowed nested Box matches evaluate their reference once. [Analysis tests](../../crates/memobits-analysis/tests/borrow_match.rs) and [Wasm tests](../../crates/memobits-wasm/tests/borrow_match.rs) cover lowering and the live loan. | Reference-valued block results and owned matches through multiple Box levels retain their existing restrictions. Changing the language contract requires owner approval. |
| C · Numeric safety | [Numeric verification](numeric-verification.md) covers independent integer boundaries, casts and traps. The constant evaluator now rounds directly to f32. | The matrix samples boundaries and does not enumerate all operands. |
| D · Portable Core | See [bounded keys](#bounded-keys) and [HTTP search](#http-byte-search) for earlier comparisons. The HTTP parser retained its original loop after the trial showed slower runtime and larger artifacts. | General borrowed slices and iterator adapters need a lifetime and workload decision. General hash storage and public bounded-key collections remain unshipped. |
| E · Robustness and hosts | [Differential generation](differential-generation.md) covers parser mutations, ownership, IR and Core execution. This report records workload and host checks with artifact identity and capability limits. | The corpus is bounded. Use the [isolated Worker](../../crates/memobits-runner/web/README.md#isolated-execution) for deadlines and termination. The [interactive host](browser-applications.md) has separate capability limits. |
| F · Measurement and delivery | This report describes timing, artifact size, linear pages and reservation instrumentation, including measurement limitations. | Reservation counts do not establish copied bytes or live allocation size. Compare measurements under the documented conditions. |

The round keeps existing language and public storage contracts. Proposals affecting those contracts require owner decisions. See the [roadmap](../roadmap.md#work-list) and [verification contract](verification.md).

## Earlier Core comparisons

The comparison uses the Rust source on the master branch, consulted in
December 2026. Source links can change as Rust evolves.

- [core iteration](https://github.com/rust-lang/rust/blob/master/library/core/src/iter/mod.rs)
  distinguishes shared, mutable and consuming traversal.
  [core slices](https://github.com/rust-lang/rust/blob/master/library/core/src/slice/mod.rs)
  provide checked ranges and traversal.
- [alloc vectors](https://github.com/rust-lang/rust/blob/master/library/alloc/src/vec/mod.rs)
  own growable storage, and [alloc strings](https://github.com/rust-lang/rust/blob/master/library/alloc/src/string.rs)
  maintain UTF-8.
- [std](https://github.com/rust-lang/rust/blob/master/library/std/src/lib.rs)
  includes host services and threading. Its [hash map](https://github.com/rust-lang/rust/blob/master/library/std/src/collections/hash/map.rs)
  uses a randomly seeded default hasher with host entropy.

Memobits already supports indexed loops, string scalar traversal, byte
access, checked UTF-8, string splitting, scoped collection visits and checked
byte windows. ByteView.find adds bounded byte search without allocating.
The HTTP parser trial below retained its original byte loop after measurement.
General borrowed slices and mutable overlapping views need a separate lifetime
contract. A general iterator adapter hierarchy and additional text APIs need
workload evidence. Host facilities remain behind explicit capabilities.

## Bounded keys

Run `node benchmarks/bounded-keys.mjs /path/to/mb` to compare Core Wasm
in Node. The workloads model stock-ledger SKU values 101, 202, 303 and
event-replay account values 7, 8. These applications accept arbitrary u32
keys. The benchmark deliberately restricts its keys to the listed sample
domain. The alternatives are fixed arrays indexed by key, including an
i32 membership slot per key for sets. They are not packed bitsets.
The benchmark uses scalar values and repeated access to one key, with
initialization and verification included in the timed call.

The separate [verification program](../../benchmarks/bounded-keys-verify.mb)
checks visit order after replacement and duplicate insertion, and checks
ascending slot traversal. Run it as `src/main.mb` in a fixed-memory project.
Both implementations use scalar values in this comparison. Ownership of
noncopyable values remains outside the measured scope.

A Linux x86-64 Node 20 run using the baseline compiler gave these fixed
memory medians in milliseconds. A low-priority Cargo build ran in the background.
Results depend on the machine and engine.

| Workload | IntMap | Slots | IntSet | Membership slots |
| --- | ---: | ---: | ---: | ---: |
| Stock | 6.461 | 1.585 | 5.151 | 1.381 |
| Replay | 4.749 | 1.303 | 5.790 | 1.478 |

The stock and replay arrays occupy 1216 and 36 bytes respectively per
array. Instrumented guest reservation helpers reported 3 calls / 48 bytes
and 2 calls / 24 bytes for the maps, and 2 calls / 32 bytes and 1 call /
8 bytes for the sets. Slot reservation counts are unavailable because the
benchmark does not instrument a reservation helper for these arrays.
These are requested bytes, excluding allocator overhead. All cases also
ran with growable memory and checked their results.

Direct indexing is useful only with a known small key domain. Scanning slots
in index order gives ascending keys, whereas collection visits follow stored
entry order. Slots need separate presence information when zero is a valid
value. They cannot replace general maps for sparse arbitrary keys or owned
values without additional design. Keep the prototype in the benchmark.

## HTTP byte search

Run `node benchmarks/http-byte-search.mjs target/debug/mb` from the repository
root. The harness builds the parser at `738b9f32` and `25d06fda` with the
same compiler and types. Each timed call loads five requests from the
[HTTP parser tests](../../examples/apps/http11-parser/src/parser.mb) and
checks 10,000 parses, including valid requests, missing hosts and invalid
content lengths. It also checks oversized input. Loading and checking are
included in the timed call. Each variant has three warmups and nine samples.

| Memory | Before ms | After ms | Before bytes | After bytes | Pages |
| --- | ---: | ---: | ---: | ---: | ---: |
| Fixed | 14.698 | 17.662 | 16342 | 17773 | 17 |
| Growable | 14.407 | 17.325 | 16340 | 17771 | 17 |

These historical medians used the compiler at `25d06fda`, Node 20.20.2 on
an AMD Ryzen 9 9950X, pinned to CPU 3.
A low-priority Cargo build ran in the background. The new parser was about
20% slower and 1,431 bytes larger in this harness. Reservation helper
instrumentation could not identify the helper in these artifacts, so
reservation counts are unavailable. Equal page counts do not establish equal
peak stack use. The results include the full parser and harness, and do not
isolate individual searches. They support retaining the original byte loop
for this parser pending improvements to the generated search code.

### Absolute-index search

The final run used compiler
`75ebb375c05624c681fcce4392fb97da0dbaab62d5e61d295d7fcdcf6234d9cc`.
The command was `nice -n 8 taskset -c 3 node benchmarks/http-byte-search.mjs /path/to/mb`.
The updated harness checks the exact oversized-input error (MalformedHeaders,
code 3) and measures memory after execution. The historical run above only
checked that oversized input failed and measured initial memory.

| Memory | Before ms | After ms | Before bytes | After bytes | Final pages |
| --- | ---: | ---: | ---: | ---: | ---: |
| Fixed | 14.816 | 17.014 | 16351 | 17702 | 17 |
| Growable | 14.522 | 17.340 | 16349 | 17700 | 17 |

The absolute-index variant remained about 15% slower under fixed memory and
19% slower under growable memory in this workload. Reservation counts remained
unavailable. Eight byte-I/O tests and seven HTTP parser tests passed.

The generic API remains useful for searching checked ranges with relative
offsets and no allocation. The HTTP parser retains its original loop given
the measured runtime and artifact costs of the trial.
