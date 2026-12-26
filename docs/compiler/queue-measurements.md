# Queue measurements

The Core Queue currently stores a List and removes index zero. The Wasm
backend copies the remaining tail on each dequeue. The cost grows with
queue depth and element width. The existing implementation is retained.

## Method

Run `node benchmarks/queue.mjs /path/to/mb`. The script builds stripped
Core modules using the supplied compiler and executes them in Node's
WebAssembly engine (Node v20.20.2). Each guest verifies FIFO values and returns 42 on
success. Each instance receives ten warm-up calls, followed by eleven
samples of ten calls each. The table reports the median milliseconds per
call. Setup and cleanup are included. Fixed runs use eight heap pages.
Growable runs use the default growable allocator. Times depend on the
machine and engine.

The alternating workload keeps the queue at its initial depth for 2,048
dequeue/enqueue pairs. The full drain fills a queue and checks every dequeued value in order.
The prefilled ring proxy uses a List of u32 with
indexed replacement and a rotating head. It represents an idealized
fixed-depth ring, without general Queue growth, ownership transfer,
reserve, shrink, or visiting. The event burst uses three-field records and
repeatedly fills and drains three entries, matching the pending limit in
[Event Replay](../../examples/apps/event-replay/src/main.mb).

## Baseline

The following measurements use the compiler at af1d7d97.

| Depth | Fixed Queue | Fixed ring proxy | Growable Queue | Growable ring proxy | Fixed drain | Growable drain |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 0.0646 | 0.0171 | 0.1253 | 0.0095 | 0.0002 | 0.0001 |
| 3 | 0.0766 | 0.0146 | 0.0765 | 0.0123 | 0.0002 | 0.0003 |
| 8 | 0.0677 | 0.0092 | 0.0736 | 0.0192 | 0.0008 | 0.0007 |
| 32 | 0.0735 | 0.0104 | 0.0696 | 0.0135 | 0.0011 | 0.0027 |
| 128 | 0.0767 | 0.0100 | 0.0719 | 0.0118 | 0.0060 | 0.0055 |
| 512 | 0.0898 | 0.0119 | 0.0880 | 0.0148 | 0.0137 | 0.0140 |
| 1024 | 0.1219 | 0.0256 | 0.1343 | 0.0151 | 0.0385 | 0.0347 |
| 4096 | 0.2221 | 0.0269 | 0.2212 | 0.0271 | 0.2308 | 0.2366 |
| 8192 | 0.3682 | 0.0397 | 0.3693 | 0.0435 | 0.6722 | 0.6981 |

The event burst takes 0.4305 ms fixed and 0.4250 ms
growable per call for 2,048 batches.

## Fixed heap fit

Run `python3 benchmarks/queue-fit.py /path/to/mb`. The script tries
explicit fixed heap sizes from one page upward with a 4,096-byte stack.
It uses the 20,000-element Queue, IntSet and two List constructors from
the fixed-heap capacity test. The comparison substitutes a
`List<u32?>` for the Queue, representing vacant ring slots.

The Queue fits in **5 heap pages**, while the optional-slot surrogate
requires **7 heap pages**. Both programs verify all four capacities.
The original automatic sizing test reports six total memory pages,
including the stack page.


## Decision

Keep the existing Queue representation for now. A general ring would
need a way to move an owned value out of a slot while retaining the
allocation. Representing vacant slots as `T?` increases the stride of
primitive elements and breaks the existing fixed-heap capacity fit.
A ring backed by raw storage could avoid that cost, but would require
new allocation and cleanup support, including wrapped growth and
fallible reservation. The prefilled proxy does not establish the
performance of such an implementation.

A swap-and-pop approach needs extra bookkeeping for displaced entries
and must preserve logical order across consecutive dequeues, visits,
growth and shrink. A two-stack queue can amortize transfers, but
capacity and fallible reservation must account for both stacks.
These alternatives need dedicated correctness and memory measurements
before changing the public implementation.

[Rust VecDeque](https://doc.rust-lang.org/std/collections/struct.VecDeque.html)
provides an example of a growable ring with front removal and an
explicit operation to make the contents contiguous.

## Verification

Run `cargo test -p memobits-cli --test queue_fifo` for source, Wasmi,
Wasmtime and component checks under fixed and growable allocation.
The fixed refusal fixture repeatedly returns and releases a heap-owned
string. The FIFO fixture exercises 16,384 owned string cycles within a
one-page heap.
