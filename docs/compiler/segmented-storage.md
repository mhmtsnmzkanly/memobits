# Initialized storage for Core collections

This experiment starts at `47b51972`. It keeps public Core collections, source
rules, IR, the Wasm ABI and the allocator unchanged. [Segments and its FIFO
adapter](../../benchmarks/queue-segments.mb) are benchmark types. Their
metadata is private to the experiment by convention within its source module.
They should remain internal if reused across module boundaries.

## What the storage must prove

A reserved byte range may hold stale bits. Only a live slot owns a value.
Reading, lending or destroying a spare slot is invalid, even if its bytes
happen to be zero. Assigning over a live owner must release it or transfer it
exactly once. Physical movement can leave stale bytes outside the live range.
Logical removal provides no erasure guarantee.

- Rust's [MaybeUninit](https://doc.rust-lang.org/std/mem/union.MaybeUninit.html)
  permits storage before a valid value exists. Its caller must prove
  initialization before extraction and arrange cleanup of initialized parts.
  [Vec](https://doc.rust-lang.org/std/vec/struct.Vec.html#guarantees)
  encapsulates this for an initialized prefix and
  [VecDeque](https://doc.rust-lang.org/std/collections/struct.VecDeque.html)
  permits a live sequence split around the end of an allocation.
- [Zig's undefined](https://ziglang.org/documentation/0.14.1/#undefined)
  relies on the programmer to overwrite an unspecified value before use.
  [Go's zero value](https://go.dev/ref/spec#The_zero_value) provides defined
  initial values. Neither makes an arbitrary Memobits owner a valid empty
  slot. A live numeric zero must also remain distinguishable from vacancy.

The existing compiler already supplies a useful boundary. A
[List descriptor](../../crates/memobits-core/src/list_descriptor.rs)
stores a data address, length and allocation handle. Reservation can acquire
space without constructing any elements. The IR's ListPush and ListRemove
are [lowered together with ownership operations](../../crates/memobits-wasm/src/emit/instructions/lists.rs).
Append obtains a destination and writes the moved value without exposing
a partially written slot to user code. Owned sources are cleared. Removal
checks the index, transfers the result, shifts the remaining prefix and
shortens it. [Cleanup](../../crates/memobits-wasm/src/emit/cleanup.rs)
walks the length of each owning List before releasing its allocation.
This works recursively for a directory of Lists. A trap aborts guest execution.
The experiment relies on normal returns and explicit failure results for
cleanup and makes no claim about resumable unwinding after a trap.

## A ring of dense prefixes

The earlier [optional ring](../../benchmarks/queue-ring.mb) assigns a valid
`None` to every spare slot. Here each block reserves 64 elements of type
`T` and its length identifies its initialized prefix. A circular directory
contains only initialized List descriptors, including those of empty blocks.
There is no per-element occupancy tag. The spare space costs one extra
block, a 12-byte descriptor per block, allocation headers, directory
rounding and any geometric growth slack.

- With D allocated blocks the guaranteed capacity is 64 × (D − 1) for D > 0,
  otherwise zero. The count is the sum of all live block lengths. Blocks
  outside the circular live range are empty. Only the first and last live
  blocks can be partial. A full last block and a partial first block waste
  at most 63 positions, so another empty block exists whenever a push below
  capacity needs one. The first push reserves two blocks.
- A push reserves before consuming its argument. Failure returns that owner.
  A pop moves element zero of the first block out and advances the directory
  head only when that block empties. The last stale copy lies beyond the
  shortened prefix. Dequeue needs no allocation and moves at most 63 other
  elements, independent of queue depth. This is O(1) for fixed element
  width, with up to 63 × sizeof(T) bytes of shifting per operation.
- Growth checks count addition and rejects lengths above 4,294,967,232,
  the largest full block multiple representable in u32. It reserves directory
  space, rotates the old directory by swapping descriptors, then appends
  empty preallocated blocks. The old modulus applies through rotation.
  A failed geometric request can fall back to the required size. If the
  minimum is unreachable, added blocks are popped and released. Logical
  capacity, contents and FIFO order survive. Directory allocation, head
  position and allocator fragmentation can change. A false result does
  not imply identical physical memory usage.
- Shrink normalizes first, retains at most one spare beyond the live blocks
  and drops all blocks when empty. Visits borrow only the live prefixes.
  The usual exclusive-access rules reject mutation during a visit and
  reuse of a consumed argument. Storage never returns a reference to spare
  capacity. Early returns clean the prefixes already initialized.

A future single-allocation design could instead use an opaque compiler-owned
descriptor with head, length, capacity and allocation identity. It would
need checked logical indexing and up to two live spans for iteration,
relocation and cleanup. An exclusive append would initialize before publishing
the new span. A take would unpublish and transfer one owner in one operation.
Fallible relocation would allocate first, then move without callbacks or
fallible steps and release the old allocation without dropping transferred
owners. A partially constructed destination would need a cleanup guard for
its initialized spans. Every IR path including moves, branches and early
returns would have to respect those transitions. Sparse arbitrary holes
would require additional occupancy information. This proposal has no
public raw-slot operations and is not implemented here.

## Reproduction

From the repository root use a default debug CLI built from the baseline.
The benchmarks use the [previous workloads and counters](queue-measurements.md#reproduction).
The two Core labels use the same binary here. The second is a repeat control.
Use an empty, trusted export directory visible to Chromium. The driver uses
a fresh browser profile and disables the sandbox only when run as root.

```sh
mb="$PWD/target/debug/mb"
out=$(mktemp -d "$PWD/queue-wasm.XXXXXXXX")
QUEUE_WASM_DIR="$out" QUEUE_WASM_AND_NODE=1 node benchmarks/queue-compare.mjs "$mb" "$mb" >node.jsonl
node benchmarks/queue-chromium.mjs "$out" >chromium.jsonl
QUEUE_RESERVE_ONLY=1 node benchmarks/queue-compare.mjs "$mb" >reserve.jsonl
node benchmarks/segments-collections.mjs "$mb" >collections.jsonl
python3 benchmarks/queue-fit.py "$mb"
python3 benchmarks/queue-prototype-fit.py "$mb"
node benchmarks/list-growth.mjs "$mb"
cargo test --locked -p memobits-cli --test queue_fifo
MEMOBITS_REVIEW=1 cargo test --locked -p memobits-cli --test alloc_layer collection_scaling -- --nocapture --test-threads=1
```

On Linux x86-64, Ryzen 9 9950X, rustc and Cargo 1.99.0, the CLI SHA-256
was `ba64ea6509ae1f693a39c5169c5f51d64d055752f11a9b05c9da2e65f2eb9b12`.
The segmented source SHA-256 was
`41fdfbb308894f8595bbd561cf974d38c1d5517bcfba3a9ecfe9ed43aea977d7`.

### Space and allocation pressure

An empty queue reserved for 8192 entries isolates the slot representation
from string construction and incremental growth. The table reports requested
payload bytes at the guest reservation helper, followed by total linear
memory pages in parentheses. The counts exclude headers and rounding.

| Type | Core | Optional ring | Two stacks | Segments |
| --- | ---: | ---: | ---: | ---: |
| u32 | 32768 (17) | 65536 (18) | 32768 (17) | 34572 (17) |
| 32-byte record | 262144 (21) | 327680 (22) | 262144 (21) | 265740 (21) |
| string | 98304 (18) | 131072 (19) | 98304 (18) | 100620 (18) |

For u32 the extra 1804 bytes are 129 descriptors and 64 spare words.
This uses **130 helper calls** versus one for each alternative. Optional
slots cost 8, 40 and 16 bytes for these types, respectively. An empty
reserved segmented queue does not initialize any T payloads.

The fixed 20000-item test retains an IntSet and two Lists across FIFO
fill and drain with a 4096-byte stack. The segmented fit probe checks
`try_reserve(20000)` to distinguish refusal from a guest assertion.
Minimum heap pages were 5 for Core, 7 for the optional ring, 5 for stacks
and 5 for segments. All four passed one-page refusal and FIFO checks.
Automatic fixed sizing succeeded for Core and stacks. Both rings exhausted
the automatic heap. The estimator does not account for this indirect
reservation pattern. A five-page explicit fit cannot establish that every
existing fixed-memory program will continue to work.

### Wasmi and Wasmtime

These are medians in ms with preallocated u32 queues, 2048 pairs including
a checked try_enqueue, eight fixed heap pages, initialization per invocation
and ten measured calls on a reused instance. Every instance retained nine
total pages. Setup, first-call fuel and samples are separate in the log.
The fill and cleanup costs grow with depth even with a bounded pop.

| Engine | Depth | Core | Optional ring | Two stacks | Segments |
| --- | ---: | ---: | ---: | ---: | ---: |
| Wasmi | 3 | 0.520 | 0.715 | 0.768 | 0.984 |
| Wasmi | 128 | 0.537 | 0.693 | 0.760 | 1.028 |
| Wasmi | 1024 | 0.610 | 0.805 | 0.793 | 1.230 |
| Wasmi | 8192 | 1.159 | 1.587 | 1.226 | 3.404 |
| Wasmtime | 3 | 2.665 | 2.695 | 2.688 | 3.835 |
| Wasmtime | 128 | 2.695 | 2.766 | 2.719 | 3.952 |
| Wasmtime | 1024 | 2.683 | 3.330 | 2.712 | 4.450 |
| Wasmtime | 8192 | 3.030 | 7.069 | 2.774 | 8.485 |

### Other collections

The [collection probe](../../benchmarks/segments-collections.mjs) runs
fixed and growable guests at sizes 128, 1024 and 4096. It appends i32s
and checks insertion order. The Map and Set comparisons insert unique
i32 keys with linear duplicate checks and verify the resulting order
and values. The segmented variants use a visitor to scan live entries.
They are workload models, with callback overhead included. They do not
implement the full Map or Set API. The following growable Node medians
in ms are for 4096 items.

| Workload | Core | Segments | Core / segmented helper bytes | Total pages each |
| --- | ---: | ---: | ---: | ---: |
| List | 0.044 | 0.135 | 34944 / 35816 | 17 |
| Map | 23.515 | 46.245 | 69888 / 68584 | 18 |
| Set | 17.685 | 46.192 | 34944 / 35816 | 17 |

Each comparison went from 10 to 135 helper calls. The small Map payload
saving did not reduce pages. Linear lookup still dominates. The separate
4096-wide-record List growth control passed push and try_push under both
policies. No storage change to these collections is justified by the data.

### Node and Chromium

The [Node driver](../../benchmarks/queue-compare.mjs) ran 360 cases,
including 72 duplicate Core controls. The [Chromium driver](../../benchmarks/queue-chromium.mjs)
verified the SHA-256 of each exported file before passing its bytes to
HeadlessChrome 159. All 288 distinct workload combinations passed on both
hosts with matching hashes. A repeat using an isolated compiler copy
confirmed the same hashes as the first run. Tables use the repeat, the
Core candidate label and medians of eleven calls after five warmups.
These cycles start empty, fill, execute 32768 dequeue/enqueue pairs and
drain. They differ from the preallocated engine comparison above.
Both memory policies, four depths, three payloads and cycle, burst and
drain workloads ran. The tables show selected cycles in ms.

| Host | Heap | Element | Depth | Core | Optional ring | Two stacks | Segments |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: |
| Node 20.20.2 | growable | u32 | 3 | 0.712 | 0.873 | 1.516 | 1.636 |
| Node | growable | u32 | 8192 | 5.297 | 1.209 | 1.713 | 2.205 |
| Node | growable | wide | 8192 | 58.885 | 2.666 | 3.920 | 4.730 |
| Node | growable | string | 8192 | 27.340 | 6.061 | 6.910 | 8.255 |
| Node | fixed | wide | 8192 | 58.607 | 2.518 | 3.467 | 4.585 |
| Chromium | growable | u32 | 3 | 0.5 | 0.6 | 1.1 | 1.2 |
| Chromium | growable | u32 | 8192 | 4.9 | 0.9 | 1.2 | 1.6 |
| Chromium | growable | wide | 8192 | 55.5 | 2.1 | 2.5 | 3.3 |
| Chromium | growable | string | 8192 | 23.8 | 3.7 | 4.0 | 4.9 |
| Chromium | fixed | wide | 8192 | 55.5 | 2.0 | 2.5 | 3.3 |

At depth 8192, growable Node cycles used 18, 24 and 23 total pages
for Core u32, wide and string respectively. Segments used 18, 25 and 22.
The fixed matrix retained 529 pages including the stack. Chromium timing
resolution limits comparisons of short samples.

## Regression evidence and decision

The [shared suite](../../crates/memobits-cli/tests/queue_fifo.rs) checks
source, Core Wasmi, Core Wasmtime and Component execution, a 12000-step
oracle, 16384 owned string cycles, early visit termination and invalid
borrow/consume diagnostics. The [wrapped growth test](../../crates/memobits-cli/tests/fixtures/queue/segments_growth.mb)
uses five blocks, owned nested records, 145 rotations, growth, shrink,
ordered visits and the first capacity above the representable block limit.
The [one-page pressure test](../../crates/memobits-cli/tests/fixtures/queue/segments_pressure.mb)
repeats early returns from partially allocated storage 128 times,
then checks wrapped refusal, unchanged logical capacity, return of an
owned value, retry and FIFO recovery. The flat 2730-element pressure
fixtures depend on a different allocation geometry.

Keep the production Queue. The segmented prototype bounds movement and
meets the explicit five-page case, but introduces many allocations, misses
automatic sizing and loses on the small and preallocated workloads above.
Infallible reserve also uses an assertion on failure in this prototype.
Preserving Core's allocation diagnostic, proving automatic heap estimates
and controlling fragmentation are prerequisites for a production change.
