# Queue measurements

[Phase 8](refactor/phase-8.md) remeasures all four implementations after
List append and Wasm encoding changes, including a separate 20,000-item
Core Queue workload with fixed and growable memory.

The [segmented storage follow-up](segmented-storage.md) adds a fourth
implementation to the current scripts. The tables below describe the original
run before that prototype was added.

The existing Core Queue stores a List and removes index zero. Each removal
shifts the remaining elements. The generic prototypes exercise two alternatives
with the same element types and FIFO checks.

- The [ring](../../benchmarks/queue-ring.mb) stores optional slots and tracks
  the head and count. It reuses slots across cycles. Growth normalizes the
  wrapped storage and initializes new slots. Optional values and ownership
  operations affect the layout and cost.
- The [two stacks](../../benchmarks/queue-stacks.mb) append to an incoming
  List and reverse it into an outgoing List when the latter is empty.
  Geometric reservation provides amortized growth. A constrained allocator
  can force use of spare outgoing storage, which requires moving elements.
  The usual amortized argument assumes successful geometric growth and
  excludes this fallback. Individual transfers can take linear time.
- [Rust's VecDeque](https://doc.rust-lang.org/std/collections/struct.VecDeque.html)
  uses a growable ring buffer. [Cornell's amortized analysis notes](https://www.cs.cornell.edu/courses/cs3110/2012sp/recitations/rec21.html)
  explain geometric growth and the distinction between amortized and
  individual operation costs.

## Reproduction

Run from the repository root with two built compiler executables. Use the
baseline at e2d7a246 and the candidate built from the checkout being tested.

```sh
node benchmarks/queue-compare.mjs /absolute/path/to/baseline/mb /absolute/path/to/candidate/mb > queue-results.jsonl
python3 benchmarks/queue-fit.py /absolute/path/to/baseline/mb
python3 benchmarks/queue-prototype-fit.py /absolute/path/to/candidate/mb
node benchmarks/list-growth.mjs /absolute/path/to/baseline/mb
node benchmarks/list-growth.mjs /absolute/path/to/candidate/mb
```

The benchmark builds real Core Wasm using identical workloads for each
variant. It tests fixed and growable allocation, sizes 3, 128, 1024 and
8192, and u32, 32-byte records and allocated strings. Cycles perform 32768
dequeue/enqueue pairs after filling the queue. Bursts repeatedly fill and
drain it. Drain measures a single fill and drain. Every removed value is
checked in FIFO order. Strings include construction and verification costs.
The separate fit check holds a 20000-element queue, an IntSet and two Lists
live and exercises fill and drain. It also checks refusal and FIFO under a
one-page fixed heap.

Timing uses pristine Wasm, five warmup calls and the median of eleven calls.
Each call uses a fresh instance, with instantiation outside the timer.
The runner reports guest execution time, including setup and cleanup.
It uses Node's WebAssembly engine. Timings vary with JIT decisions, machine
load and allocator state. Fixed runs reserve 512 heap pages in addition to
stack and other static memory. Reported pages are total linear memory pages
of a separate instrumented instance after execution.

A separate instance instruments the guest allocator reservation helper.
Counters report helper calls and requested payload bytes, including string
construction, verification, and growth. Requests count even when a block is
reused or a request fails. They do not measure physical allocations, headers,
rounding, bytes copied, or in-place extensions that bypass the helper.
A known List<u32> allocation checks the counter at startup. The helper
signature is tied to the current Wasm emitter and the script fails if it
cannot identify it. Compare successful runs only. Errors are emitted
explicitly for each failed case.

## Results

The baseline is e2d7a246. The final candidate executable and prototype source hashes were

- `mb-base` `2ca724d35f252567a4c9bbb58db11e8bb54e0f255ce450337691a08c046e2a4b`
- `mb-final` `80915c75ff43067018341e9205c262a43f8072f77aaf3121c853b00240e98088`
- `queue-ring.mb` `41056e4b4cb5f825764ed47cf8de7aea47a9ca7ec126d0b203439f87194af032`
- `queue-stacks.mb` `765861be7b1ca2a2013fb832fbdb66fb9aa59796773137b0127987acd84cc284`

All 288 combinations passed FIFO checks. The environment was AMD Ryzen 9 9950X 16-Core Processor, Linux x86-64, Node v20.20.2. The compiler builds are debug executables. Node executes stripped Core Wasm using its native WebAssembly engine. The JSONL includes raw sorted samples, minimum, maximum, median and artifact size.

Growable cycle medians in milliseconds follow. Core baseline and candidate
use their respective compilers. The prototypes use the candidate compiler.

| Element | Depth | Core baseline | Core candidate | Ring | Stacks |
| --- | ---: | ---: | ---: | ---: | ---: |
| u32 | 3 | 0.655 | 0.702 | 0.818 | 1.496 |
| u32 | 128 | 0.868 | 0.685 | 0.811 | 2.614 |
| u32 | 1024 | 1.346 | 1.341 | 0.834 | 1.513 |
| u32 | 8192 | 5.654 | 5.472 | 1.217 | 2.765 |
| wide | 3 | 2.309 | 1.907 | 1.847 | 2.602 |
| wide | 128 | 2.627 | 2.715 | 1.745 | 2.394 |
| wide | 1024 | 6.156 | 6.147 | 1.933 | 2.553 |
| wide | 8192 | 60.033 | 59.973 | 2.549 | 3.263 |
| string | 3 | 4.783 | 4.784 | 4.701 | 5.466 |
| string | 128 | 5.089 | 5.117 | 4.549 | 5.626 |
| string | 1024 | 6.414 | 6.352 | 4.753 | 5.620 |
| string | 8192 | 27.866 | 27.439 | 6.012 | 7.051 |

Fixed-heap cycle medians at the smallest and largest depths follow.

| Element | Depth | Core baseline | Core candidate | Ring | Stacks |
| --- | ---: | ---: | ---: | ---: | ---: |
| u32 | 3 | 0.704 | 0.686 | 0.846 | 1.566 |
| u32 | 8192 | 5.573 | 5.473 | 1.177 | 1.768 |
| wide | 3 | 1.915 | 1.932 | 1.816 | 2.523 |
| wide | 8192 | 61.203 | 61.928 | 2.663 | 3.284 |
| string | 3 | 4.935 | 4.779 | 4.844 | 5.649 |
| string | 8192 | 35.949 | 30.812 | 5.994 | 7.935 |

At depth 8192 the growable wide burst took 27.433 ms for Core candidate,
2.077 ms for ring and 2.684 ms for stacks. The corresponding drain took
6.981, 0.782 and 0.669 ms. Results include filling and checking values.

Allocation counters and total linear memory pages for 8192-deep growable cycles follow.

| Element | Variant | Calls | Requested bytes | Pages |
| --- | --- | ---: | ---: | ---: |
| u32 | core-candidate | 11 | 84104 | 18 |
| u32 | ring | 14 | 131064 | 19 |
| u32 | stacks | 21 | 168120 | 19 |
| wide | core-candidate | 11 | 509504 | 24 |
| wide | ring | 14 | 655320 | 27 |
| wide | stacks | 20 | 887104 | 28 |
| string | core-candidate | 81931 | 1125332 | 23 |
| string | ring | 81934 | 1141028 | 23 |
| string | stacks | 81943 | 1321892 | 26 |

The 20000-element fit requires 5, 7 and 5 fixed heap pages for Core, ring
and stacks respectively. Automatic sizing passed for Core and stacks.
The ring exhausted its automatically sized heap because its indirect
allocation is outside the estimator's current coverage. All three passed
the one-page refusal test. The old optional-slot List surrogate also
required 7 pages. The old `queue.mjs` rotating u32 List proxy does not
implement a generic queue and provides no evidence of owned-value performance.

## List growth

The direct [List benchmark](../../benchmarks/list-growth.mjs) fills and
checks 4096 wide records. Values below are median milliseconds, reservation
calls, requested payload bytes and total pages. A refusal ends the fixed
baseline try_push run early, so its timing covers less work.

| Compiler | Allocator | Method | Status | ms | Calls | Bytes | Pages |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: |
| Baseline | fixed | push | 42 | 0.207 | 10 | 246912 | 145 |
| Baseline | fixed | try_push | -1 | 3.824 | 159 | 8388480 | 145 |
| Baseline | growable | push | 42 | 0.202 | 10 | 246912 | 20 |
| Baseline | growable | try_push | 42 | 629.867 | 2088 | 201720576 | 3096 |
| Candidate | fixed | push | 42 | 0.202 | 10 | 246912 | 145 |
| Candidate | fixed | try_push | 42 | 0.406 | 41 | 426784 | 145 |
| Candidate | growable | push | 42 | 0.192 | 10 | 246912 | 20 |
| Candidate | growable | try_push | 42 | 0.441 | 42 | 525056 | 26 |

The candidate extends eligible large allocations only when they are at the
heap tail and the requested extent fits within already committed memory.
Non-tail allocations retain exact-growth churn. The stripped growable
try_push artifact increased from 2706 to 2805 bytes, an increase of 99 bytes.
The push artifact remained 2273 bytes.
The reservation counter excludes those extensions, so its byte count
cannot be interpreted as total bytes moved. List growth changes can benefit
maps and sets that use Lists as well.

## Decision

Keep the current public Queue. Both prototypes improve large-depth cycles
substantially, while small queues often favor the existing implementation.
The ring requires more fixed heap space and can use more linear pages.
The stacks can also use extra pages and incur transfer latency. A raw
storage ring could reduce optional-slot overhead but needs ownership-aware
initialization, movement and cleanup. A head offset with periodic
compaction retains dead space and introduces compaction costs. The existing
representation retains its depth-dependent dequeue cost.

The ring transfers an owned optional slot with `replace(slot, None)`.
Swapping indexed slots during normalization must preserve ownership of the
referent while accessing the shared List. The referent tracking fix makes
that sequence safe to lower and clean up. A tag-free ring would need
storage operations for uninitialized slots, moving out without dropping
the transferred value, and dropping only live elements on cleanup. The
prototype uses existing optional slots and indexed operations to do this.
The List growth change also applies to other List users, including maps and
sets. Their workloads and contracts require separate measurements.

## Engine comparison

Run the companion benchmark from the repository root after building the
default CLI and test dependencies.

~~~sh
MEMOBITS_REVIEW=1 cargo test --locked -p memobits-cli --test alloc_layer collection_scaling -- --nocapture --test-threads=1
~~~

The companion uses preallocated queues and eight fixed heap pages. It runs
2048 cycles per call on the same instance, with warmups
and ten measured calls. The following medians are milliseconds. These
measurements use different setup and execution conditions from the Node runs.
Wasmi uses the repository's development profile with optimization level 3.
Engine setup time and first-call fuel are reported separately by the test.

| Depth | Core Wasmi | Ring Wasmi | Stacks Wasmi | Core Wasmtime | Ring Wasmtime | Stacks Wasmtime |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 3 | 0.529 | 0.688 | 0.755 | 2.850 | 2.870 | 2.810 |
| 128 | 0.551 | 0.747 | 0.760 | 2.950 | 2.940 | 2.868 |
| 1024 | 0.617 | 0.832 | 0.797 | 2.858 | 3.420 | 2.888 |
| 8192 | 1.147 | 1.700 | 1.240 | 3.019 | 7.508 | 2.910 |

The engine results reinforce the workload and engine dependence of the tradeoff.
Queue source, Wasmi, Wasmtime and Component correctness checks are covered by
`cargo test -p memobits-cli --test queue_fifo`.
