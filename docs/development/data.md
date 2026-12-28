# Bounded imports and heap sizing

Run from the repository root with Node 20.20.2 including inspector support
and an existing CLI. The matrix includes both allocator cases for the
import and label fixtures plus 56 collection cases. The runner builds in
a temporary directory sequentially and cleans up on exit.

```sh
target/release/mb run --project benchmarks/development/data/project.toml
node benchmarks/development/data/run.mjs target/release/mb
node benchmarks/development/data/run.mjs target/release/mb --matrix > target/data.jsonl
```

## Validate before moving

The [importer](../../benchmarks/development/data/src/main.mb) handles one
ASCII digit per record with a 32,768-record limit. The bound keeps sums
within u32. Callers lend both lists exclusively for a single call.
The [portable operations](../../crates/memobits-core/portable/src/algorithms.mb)
give each failure a defined owner.

| Operation | Effect |
| --- | --- |
| Count check | Code 2 leaves both lists unchanged. Subtraction runs only when the existing count fits. |
| `try_fold` | The first nondigit returns code 1. Both lists stay with the caller. No partial sum escapes. |
| `try_append` | Code 3 preserves both lists on refusal after validation. Success moves the batch in order and leaves its empty list reusable. |
| `stream` | The receiver stops at a prefix sum of 42. Its accumulator includes the stopping digit and input remains intact. |
| `map_into` | Failed reservation preserves the four old preview items. Success replaces the entire projection. The callback here does no allocation. |

The fixture repairs a malformed batch, retries a policy refusal, rejects
an overflowing reservation, fills the remaining input and checks the
full sum of 32,794. A 131,072-byte projection plus input cannot fit two
heap pages. The fixed case reports 42 after recovering. The growable case
reports 43 after successfully expanding. Both import and project a fresh
digit before returning. No trap is caught or retried.

## Inspect a fixture

The [runner](../../benchmarks/development/data/run.mjs) emits JSON Lines.
It builds stripped Core with no imports and times one call on a fresh
instance after instantiation. Three warmups precede ten trials. The output
keeps sorted samples, median milliseconds, Node version and artifact digest.
There is no fuel meter or host RSS sampling in this V8 probe.

The [observer](../../benchmarks/development/data/inspect.mjs) uses local
V8 instruction offsets on a separate copy. It checks fixed memory bounds
and the absence of `memory.grow` in code, independent of data bytes.
`grows` counts instruction sites. Page counts describe the executed path.
The observer depends on the current [allocator](../../crates/memobits-wasm/src/string_heap.rs)
and V8 disassembly format. Use only with these trusted small fixtures.

* `literalListBytes` counts the payload requested by explicitly typed
  literal u8 and u32 List constructors in the fixture source. This narrow
  syntax scan excludes aliases, library bodies, headers, alignment, control
  flow and dynamic growth. It cannot predict peak use or guarantee fit.
  `dynamicBytes` stays null. `indirectSites` counts indirect call sites.
  See the [compiler estimator](../compiler/dense-storage-research.md#fixed-heap-estimation)
  for the separate direct-call analysis.
* `staticBytes` counts initialized data segment bytes. The 1 MiB stack,
  allocator table, alignment and page padding are separate. Heap high water
  is the increase in the monotonic cursor, including headers and reusable
  space. The probe walks those blocks after return.
* Live counts increment on successful reservation and decrement on
  nonempty release. The count must finish at zero. `peakLiveBlocks` counts
  simultaneous blocks and `retainedBlocks` counts all blocks still carved
  out at return. `copyBytes` sums lengths passed to `memory.copy`, including
  descriptor copies. Scalar loads and stores are excluded. The counters
  are 32-bit and scoped to these small, single-call workloads.

All 60 cases passed on Linux x86-64 under Node 20.20.2. The 30 fixed
artifacts had equal memory bounds and no growth instruction. All 60
instrumented calls ended with zero live blocks. Times are medians with
min–max ranges. The small label workload showed high timing variance.

| Input and heap | Core bytes | Initial → final pages | Heap high water | Peak live / retained | Copy bytes | ms |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Import, fixed | 9,090 | 19 → 19 | 32,812 | 3 / 3 | 787,240 | 0.557 (0.477–0.669) |
| Import, growable | 9,116 | 17 → 19 | 163,892 | 4 / 4 | 787,256 | 0.718 (0.697–0.898) |
| Labels, fixed | 240,618 | 28 → 28 | 228 | 8 / 9 | 7,732 | 0.035 (0.027–0.878) |
| Labels, growable | 240,644 | 20 → 20 | 228 | 8 / 9 | 7,732 | 0.066 (0.064–0.104) |

The import's two literal capacities account for 32,784 bytes. Four indirect
sites and the dynamic projection make larger requests possible. The fixed
run deliberately declines one. The [label index](../../benchmarks/development/data/labels.mb)
keeps exact UTF-8 keys and uses NFC only for a separate search map. It
checks combining marks, an astronaut emoji, a rejected offset within a
surrogate pair and NFD expansion. The [Unicode 17.0.0 tables](../../crates/memobits-core/unicode/README.md)
are an opt-in source dependency. The label binary has 218,555 initialized
data bytes including literals. The digit binary has zero.

## Choosing storage

The [matrix generator](../../benchmarks/development/data/collections.mjs)
uses four fill/drain rounds at 8 and 256 entries with u32 and owned string
payloads. It checks the removed values each round. All fixed collection
cases receive eight heap pages. Compare within one operation pattern and
shape. Costs include value checking and construction.

| Case | Contract and tradeoff |
| --- | --- |
| Queue / RingQueue | Both drain FIFO. The ring reserves tagged slots and returns the owner when full. Embedded Queue can grow. |
| IntMap / Table | IntMap checks the value before deletion. The policy table transfers a key/value pair. Distinct keys spaced by the bucket count force a single chain under U32Policy at these sizes. Equality still distinguishes each key. |
| DenseSlots / SparseSlots | Dense removal can replace a hole with the last value. This run removes from the end. Sparse positions remain stable with one populated index every eight slots. |

For the fixed collection runs, each cell gives median microseconds /
heap high-water bytes. The different access patterns and overlapping
ranges preclude ranking the implementations on speed alone.

| Case | 8 u32 | 256 u32 | 8 strings | 256 strings |
| --- | ---: | ---: | ---: | ---: |
| queue | 10.8 / 40 | 63.7 / 1,032 | 12.5 / 248 | 399.1 / 7,192 |
| ring | 17.1 / 72 | 76.2 / 2,056 | 14.2 / 280 | 423.1 / 8,216 |
| dense | 13.5 / 40 | 36.4 / 1,032 | 18.5 / 248 | 337.7 / 7,192 |
| sparse | 11.2 / 136 | 112.2 / 2,616 | 15.7 / 400 | 276.7 / 12,056 |
| linear | 19.6 / 72 | 162.7 / 2,056 | 15.7 / 280 | 425.9 / 8,216 |
| hash | 21.0 / 264 | 111.7 / 8,200 | 17.7 / 472 | 333.0 / 14,360 |
| collision | 20.4 / 524 | 285.6 / 22,012 | 28.5 / 812 | 480.6 / 38,348 |

At 256 strings the ring copied 416,248 bytes versus Queue's 1,905,000
while reserving 1,024 more heap bytes at high water. Their timing ranges
overlapped (408–651 and 390–806 µs). At 256 u32 entries the single-chain
table copied 1,740,136 bytes against 157,876 for distributed keys. This
case concentrates distinct hashes in one bucket. It does not force
identical full hash values. The generated table workload checks the
returned value. The generated IntMap workload checks a borrowed value
and removes the entry separately.

Use the [one-page probe](../../benchmarks/portable-collections/README.md)
for wrapped ring refusal and the [sparse fixture](../../benchmarks/sparse-slots/src/main.mb)
for owner recovery after page allocation fails. No representation or
allocator default changes follow from this benchmark.

## Cross-engine check

With the default release CLI, Playwright and Chromium installed, run
`node benchmarks/development/data/run.mjs target/release/mb --matrix --parity`.
For each of the 60 cases the runner executes the original artifact on
Wasmi and Wasmtime with a one-billion-unit fuel ceiling, then sends the
same bytes to Chromium page and Worker instances. All four executions
matched the expected scalar result on Linux with Chromium 161.0.8219.4.
The additional Node inspection uses a separate instrumented module. No
browser memory or throughput numbers are inferred from that inspection.
The browser harness is restricted to these trusted, terminating fixtures.
