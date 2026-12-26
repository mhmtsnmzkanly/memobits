# Dense storage research

The [private Wasm experiment](../../crates/memobits-wasm/tests/fixtures/dense-ring.wat)
uses one allocation for a ring of untagged elements. It leaves the public Queue,
language rules, ABI and production allocator unchanged. The test harness uses
four-byte scalars and eight-byte owned descriptors. The latter carry an owner
identifier and a payload word. Host callbacks check exactly-once destruction.

The descriptor contains the allocation base, capacity, head and live length.
Only the live range owns elements. Push writes the entire element before
publishing its length. Pop transfers the first owner and shortens the live range.
Clear visits the live range, including its wrapped portion, then frees the
allocation. Stale bytes are never read or destroyed. A failed reserve leaves
the descriptor and live owners unchanged. Growth first attempts tail extension
when the live range is unwrapped. Otherwise it allocates a new block, transfers
the live elements, and frees the old block. The test allocator is bounded to one
Wasm page and coalesces adjacent free ranges.

The Wasm exports are test machinery and assume the harness supplies valid
ownership operations. They do not constitute a safe public raw-slot API.
The experiment does not implement a compiler-owned descriptor or arbitrary
element layouts. Traps do not provide resumable cleanup. A production design
would need to integrate type-directed destruction and control-flow ownership
checks with the compiler.

## Verification

Run `cargo test --locked -p memobits-wasm --test dense_ring`. The tests cover
wrapped cleanup, early consumer exit, failed reservation, relocation with live
owners, repeated reuse, tail extension and fragmentation by a neighboring
allocation. The fragmentation test records allocation count and peak live
payload bytes. The test allocator excludes headers and size classes, so its
measurements are not production heap estimates.

## Fixed heap estimation

The fixed heap estimator follows reachable direct calls. Capacity metadata can
identify a literal, an immutable parameter or an immutable local alias.
Previously, a constructor using a local alias had no capacity metadata even
when the parameter analysis could resolve that alias at a call site. The
constructor now records the local and the analysis resolves immutable
initializations and scalar captures to a literal or parameter.
Each incoming call site is counted separately, including repeated equal
arguments. Cycles are cut on repeated function/parameter pairs, with limits of
32 origin-resolution steps, 32 call hops and 4096 incoming call inspections
beyond the first hop per allocation site. Unknown
values, indirect calls and dynamic iteration counts remain unestimated.
The estimator is a sizing heuristic and does not guarantee a program fits.
Mutable locals and branch-dependent assignments are excluded. The
`fixed_heap_counts_immutable_capacity_aliases_per_call` and
`fixed_heap_does_not_infer_mutable_or_branch_dependent_aliases` tests in
[alloc_layer.rs](../../crates/memobits-cli/tests/alloc_layer.rs) cover alias
chains, repeated equal requests and exclusion of mutable inputs. The
existing `fixed_heap_counts_constant_capacities_forwarded_by_direct_calls`
test retains direct-call coverage.

The Segments benchmark uses `try_reserve` with loop-dependent capacities
and nested blocks. Constructor metadata does not describe these requests,
so forwarding constructor parameters does not fix its automatic fit.
See the [portable round results](portable-round.md#allocator-and-sizing-evidence)
for the explicit and automatic heap measurements.
