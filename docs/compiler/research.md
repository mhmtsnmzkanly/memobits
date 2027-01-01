# Compiler experiments and decisions

Use the [verification contract](verification.md) to establish a fresh
baseline on the target machine. The [roadmap](../roadmap.md#compiler-decision-gates)
defines which decisions require approval.

## Compiler and editor

Replay the same edit sequence with the [stdio comparison](tools/editor_latency.py).
Use the [instrumented replay](tools/README.md#editor-measurements) to separate
queue time, parsing, semantic checks and publication. Measure
median and p95 latency on an idle runner. A lower median with worse tail
latency is insufficient evidence for a production cache.

The [quiet-runner replay](https://github.com/mhmtsnmzkanly/memobits/actions/runs/50612210811)
used revision `6777ed7`, Linux x86-64, EPYC 7763 and Rust 1.100.1 in the
development profile without debug info. Each cell gives median / p95
milliseconds over 100 measured edits. Both modes parsed twice per edit
and agreed on diagnostics, stale-version rejection and cancellation.

| Edits sent together | Queue | Parse | Semantic | Publish | Handler |
| --- | --- | --- | --- | --- | --- |
| 1 | 0.029 / 0.048 | 2.928 / 2.983 | 9.054 / 9.176 | 0.102 / 0.127 | 12.160 / 12.294 |
| 10 | 54.614 / 109.390 | 2.920 / 2.982 | 9.030 / 9.154 | 0.089 / 0.129 | 12.119 / 12.285 |

Queueing dominates bursts. Evaluate skipping obsolete checks only after
applying every incremental text change and preserving request order.
A parser cache alone would leave most of the handler cost in place.

## Syntax snapshots

The [snapshot experiment](../../crates/memobits-syntax/src/parser/snapshots.rs)
retains source bytes, token spans, errors and the AST. Its local path
accepts same-width numeric edits in clean functions. The [comparison](tools/README.md#syntax-measurements)
measures full parsing, fallback, retained memory and cloning for resolution.
Equivalence tests cover malformed input, absolute ranges, grouped constants,
membership, cancellation and formatting. No production client reuses a
snapshot.

In the same run, median / p95 milliseconds for 300 functions were
2.874 / 2.922 for full parsing, 2.703 / 2.752 for a fresh snapshot,
0.514 / 0.532 for the same-width local edit and 0.177 / 0.198 for a cache
hit including the module clone. A wider edit fell back to full parsing
at 2.866 / 2.909 versus 2.880 / 2.906 for a fresh parse of that edit.
Across 32 retained modules, process peak RSS was 15,496 KiB with snapshots
and 12,168 KiB with just text and parsed trees. Keep full parsing until a
broader edit corpus demonstrates a net benefit with bounded memory.

## Compiler and execution baseline

[Quiet-runner samples](https://github.com/mhmtsnmzkanly/memobits/actions/runs/50613759368)
for `43e080c` used Rust 1.100.1 on Linux x86-64, Intel Xeon 6973P-C.
The default CLI development build with two workers and no debug info
took 81.11 s clean and 1.12 s after touching the CLI entry file.
Peak process RSS was 1,264,676 and 599,120 KiB respectively. Each build
was timed once. The table reports medians of ten trials after three
warmups with the [baseline tools](tools/README.md#compiler-and-guest-baselines).

| Project | Check ms | Core build ms | Build RSS KiB | Core bytes | Component bytes |
| --- | ---: | ---: | ---: | ---: | ---: |
| basics | 20.99 | 12.18 | 29,268 | 6,232 | 6,598 |
| arrays | 35.91 | 21.07 | 29,780 | 6,812 | 7,176 |
| generics-operators | 16.87 | 10.62 | 29,254 | 2,807 | 3,171 |
| fixed-list | 100.21 | 49.56 | 30,528 | 2,344 | 2,400 |
| core-only | 27.26 | 13.16 | 29,362 | 3,260 | 3,624 |
| csv | 168.41 | 81.71 | 32,008 | 8,278 | 8,642 |
| regex-dfa | 4,379.46 | 2,122.64 | 66,412 | 50,615 | PE006 |

The regex application uses a host import outside the component profile.
Its check cost warrants separate profiling before attributing it to a
particular compiler stage.

The release map workload used 11 Core functions. Fixed memory produced
5,674 bytes and 2,565 instructions. Growable memory produced 5,700 bytes
and 2,581 instructions. With a two-page fixed pool the reserve request
failed and the instance retained two pages. The growable instance retained
one page at a one-page cap and three pages at a five-page cap. Both
engines agreed on refusal and successful growth.

| Policy and cap | Wasmi median µs | Wasmtime median µs | Wasmi fuel | Wasmtime fuel |
| --- | ---: | ---: | ---: | ---: |
| Fixed 2 | 286.92 | 40.96 | 1,371,964 | 868,262 |
| Growable 1 | 283.07 | 41.35 | 1,372,154 | 868,269 |
| Growable 5 | 284.76 | 40.54 | 1,374,211 | 868,301 |

Fuel is engine-specific. Compare each pass with the same toolchain,
machine and inputs, using a fresh disabled run. The workflow log includes
the raw samples and setup times.

## Scalar artifact baseline

For the same CLI manifest, replace the body of `fn main() -> i32` with
each expression below. Build with `mb build --core --strip --output out.wasm`.
On `737c949`, `mb run out.wasm` and `mb run --engine wasmtime out.wasm` produced
`i32(42)` for every row. These are standalone Core Wasm sizes.

| Body | Bytes |
| --- | ---: |
| `42` | 120 |
| `6 * 7` | 198 |
| `if true { 42 } else { 41 }` | 196 |
| `let n := 6; n * 7` | 210 |

The differences justify investigating redundant arithmetic and branches.
They establish no speedup or general code-size target. Retain checked
operations when folding would change a trap, its location or whether
execution reaches it. Compare with the [compiler and guest baselines](tools/README.md#compiler-and-guest-baselines).

## Ownership and IR

Compare standalone loan checks with combined ownership validation using
the [ownership probe](../../crates/memobits-analysis/examples/ownership_cost.rs).
Preserve both move and loan diagnostics. The [effect experiment](../../crates/memobits-compiler/tests/effects.rs)
is test-only. Treat unknown calls conservatively and recursive cycles as
potentially divergent. Reordering requires a separate correctness argument.

## Memory stability

Inspect [live blocks](../../crates/memobits-wasm/src/tests.rs) across
repeated calls, including early exits and failed allocations. Compare fixed
and growable policies under [memory caps](../../crates/memobits-cli/tests/fw07_memory_stability.rs).
Distinguish retained free blocks from live owners and account for stack and
static data when comparing page counts.

## Collections

The [scaling fixture](../../crates/memobits-cli/tests/alloc_layer/measurement.rs)
covers FIFO, lookup, misses and churn. A ring must handle partial occupancy,
generic owners and allocation refusal. A hash index can improve large
workloads while costing code size and slowing small tables. Run the
[map comparison](tools/README.md#map-comparison) with a release binary
and representative key distributions. Include [collision and refusal checks](core.md#hashing-demand-decision)
before adopting a new layout.

### Index measurements

The [same-instance workload](../../crates/memobits-cli/tests/alloc_layer/measurement.rs)
inserts distinct `u64` keys, checks 128 strided hits and 128 misses, then
releases the map. It compares Core EqMap, the LRU application's chained
table, and that table with a test-only hash returning zero. The last case
forces all entries into one bucket. Every probe checks its expected answer.
These local first-call fuel counts include construction and cleanup.
Each cell shows Wasmi / Wasmtime under a one-page fixed heap.

| Keys | EqMap | Chained | One bucket |
| ---: | ---: | ---: | ---: |
| 5 | 347754 / 246392 | 403311 / 220892 | 1002777 / 630701 |
| 8 | 488899 / 356178 | 367315 / 201419 | 1498321 / 962971 |
| 64 | 3514833 / 2711024 | 692990 / 418938 | 13169279 / 8006760 |
| 128 | 7890525 / 6120093 | 1065151 / 668921 | 32281517 / 18129233 |
| 256 | 19578533 / 15235882 | 1803684 / 1168206 | 88986396 / 45009018 |

With growth allowed, each module started at one page and ran under a
two-page cap. Fixed builds started and ended at two pages including the
stack and static region. All 30 cases passed on both engines. Growth
added 182 Wasmi fuel and left Wasmtime fuel unchanged in each case.
At 256 keys fixed Core Wasm occupied 3,365 bytes for EqMap and 9,086 for
the distributed table. The [refusal tests](../../crates/memobits-cli/tests/alloc_layer.rs)
also check that a failed insertion returns both owners. The application
table's infallible insertion cannot supply that guarantee.

The [release probe](https://github.com/mhmtsnmzkanly/memobits/actions/runs/50624447802)
measured fixed-heap medians for 256 keys. Wasmtime took 775 µs for
EqMap, 70 µs for the distributed table and 1909 µs for one bucket.
Wasmi took 9205, 594 and 21000 µs respectively. These are warm calls
on one runner, including map construction and release.

Keep EqMap linear. A typical large distributed workload can justify
a separate index, but key equality alone supplies no stable hash,
small maps pay a substantial size cost and collision behavior reverses
the fuel advantage. Retain the application-specific table where the
key policy is known. See [reproduction commands](tools/README.md#map-comparison).

## Core API decisions

Use [application fixtures](../../crates/memobits-cli/tests/alloc_layer/measurement.rs)
to decide whether a reusable API adds behavior.

- A text builder needs a distinct capability such as recoverable reserve.
- Diff lookahead works with saved indices. A resumable iterator needs loan
  invalidation and early-exit cleanup guarantees.
- Define signed zero, invalid bounds and NaN behavior before sharing math helpers.
- Keep framing, byte order and checksums with the format until multiple
  consumers need the same contract.

## Constant functions

The [language rules](../language/rules.md#constant-functions) define the
accepted subset. The resolver shares function bodies across evaluations
and checks dependencies even when a function is unused. The editor and
compiler use the same limits.

### Bounded evaluation experiment

A disposable resolver prototype evaluated one-parameter integer and boolean
functions from parsed fixture bodies. It used ordinary function declarations
as an explicit test set, a parameter frame per call, a cycle check and a
budget charged once per expression visit, including argument evaluation.

**Depth alone cannot bound work.** Use `f0(x) = x * 2` and define each
successive function as `fn(x) = fprev(x) + fprev(x)` with a distinct name
at each level. Start with 21 as a `u32`. Without memoization the visit count
is `V(0) = 5`, `V(n) = 2 * V(n - 1) + 3`. No recursion is involved.

| Level | Visits to completion | Result | Median fold time |
| --- | ---: | ---: | ---: |
| 0 | 5 | 42 | 0.09 ms |
| 5 | 253 | 1,344 | 0.15 ms |
| 8 | 2,045 | 10,752 | 0.74 ms |
| 9 | 4,093 | 21,504 | 1.50 ms |
| 10 | 8,189 | 43,008 | 2.79 ms |
| 11 | 16,381 | 86,016 | 5.51 ms |

Each median covers nine fresh debug test processes with one root each.
The timer surrounded folding after parsing. These are local measurements
on a 4 GiB machine, not editor latency or release benchmarks.

A 4,096-visit limit stopped levels 10, 16 and 24. Production charges
expression visits inside function bodies, including nested calls and their
arguments. The prototype also charged the outer call and argument.
A separate limit of 1,048,576 visits bounds combined work across declarations
in one folding pass. Measure editor latency under many independent roots
before raising either limit.

## State, visibility and effects

### Function-local storage

The [cache simulator](../../examples/apps/cache-sim/src/cache.mb) keeps
its clock in each cache. `access(share self, addr)` advances one timeline.
A mutable function-local `static` would couple two caches in one instance.
A Wasm global could store a scalar per instance. An addressable aggregate
would need stable storage in linear memory and a rule for releasing owned
fields. Eager initialization would need an order across dependencies.
Lazy initialization would need a guard against recursive initialization
and a policy for traps. Neither approach isolates two callers that reenter
the same instance. [Fresh test instances](../../crates/memobits-cli/tests/test_command.rs)
would mask this sharing. Pass state explicitly and use `const` for fixed
values.

### Read access

The [scheduler heap](../../examples/apps/generic-scheduler/src/heap.mb)
exposes `len()` and `peek_rank()` through `borrow self`. Returning a scalar
keeps the backing list private and does not extend its loan. A public
`readonly` list field would also expose representation and require rules
for moves, element writes, shared projections and record updates. An
accessor can survive a change of storage. [Cross-module assignment tests](../../crates/memobits-cli/tests/structs_cli.rs)
cover TE025 for writes to private fields.

### Reporting a trap

A CLI or web host can report a failed invocation at its boundary. The
[console and component test](../../crates/memobits-cli/tests/cli_cases/components.rs)
checks that output written before an assertion survives and the engines
agree on the diagnostic. A guest `on_panic` hook could allocate or trap
again after fuel or stack exhaustion. Report the original failure from
the host and discard the trapped instance. A future telemetry consumer
would need a bounded host event with no guest callbacks or resumption.

### Allocation and call effects

A fixed heap allows allocation within its pool. A lexical ban on allocation
would answer a different question. A list created in a nested scope can
escape to a caller that grows or releases it later. A second allocator
would require provenance through moves, returns and package transfers.
Keep the target policy across scopes. [Package checks](../../crates/memobits-cli/tests/fixed_memory_packages.rs)
reject conflicting source policies and page counts and detect growable
memory in nested binary dependencies of a fixed root.

The [effect summary](../../crates/memobits-compiler/tests/effects.rs)
propagates cleanup and loans through direct calls, marks recursion as
potential divergence and treats unknown indirect calls conservatively.
Before enforcing a no-allocation contract, require an application that
needs it, coverage of all reachable allocation paths including ABI copies,
and diagnostics tracing the offending call chain. Before an optimization
uses a summary, measure the benefit and analysis overhead on the same
workload and prove preservation of traps, host ordering and cleanup under
the [optimization gates](../roadmap.md#compiler-decision-gates).

## Membership

[Hangman](../../examples/apps/mini-games/src/games/hangman/rules.mb)
searches a List of letters. [Markdown](../../examples/apps/markdown/src/text.mb)
searches a fixed array of bytes. Both use primitive equality. The compiler
can reuse the collection search instruction after evaluating the needle.
The [order tests](../../crates/memobits-cli/tests/range_membership.rs)
include a right operand that updates the original needle and returns a
temporary List. Negation preserves the same evaluation and cleanup.

The inventory prototype in those tests models a possible
`core::ops::Contains<T>` as a local interface. Both arguments are borrowed.
The caller can replace an element after a search and reuse the same key.
This works through generic calls without a compiler dispatch rule.
Keep the interface local until independent collections need a shared
contract. Sets and maps already select [key identity](../../examples/guide/src/collections.mb)
for elements and keys. Searching map values is a separate traversal.
[Text search](../../examples/guide/src/text.mb) uses UTF-8 byte offsets
and accepts the empty needle even in empty text. Retain explicit methods
for these operations.

## Collection syntax

The [window prototype](../../crates/memobits-cli/tests/collection_contracts.rs)
runs generic reads, checked writes and a stateful cursor using ordinary
interfaces. Its generic read takes a loan and returns an optional scalar.
Writing takes exclusive access and reports failure before modifying the
array. The private backing array can still use built-in indexing.

- **Read indexing.** The [DFA](../../examples/apps/regex-dfa/src/dfa.mb)
  uses `items[starts[k] + j]` with internal layout invariants. An invalid
  built-in index traps. Replacing `read(w.borrow(), i)` with `w[i]` would
  hide the window's optional result and require separate rules for an
  owned element versus a loan. Keep checked reads explicit.
- **Write indexing.** `w.WriteAt::put(i, value)` reports a rejected index.
  `w[i] = value` has no result channel. Compound assignment would also
  require evaluating the receiver and index once while keeping a writable
  place alive across the right operand. Keep writes explicit for user types.
- **Slicing.** The DFA's `slice(items.borrow(), from, count)` builds an
  independent List. The source loan ends on return. Invalid indexing
  traps and growth can exhaust the fixed pool. A view spelled
  `items[from..end]` would instead prevent mutations until its last use
  and need rules for escaping borrows. The existing string slice can
  return absence for a bad UTF-8 boundary. Keep ownership and failure
  visible in each API.
- **Iteration.** `loop let Some(value) := w.next()` takes exclusive access
  for each advance. A scalar result leaves no outstanding loan. Breaking
  preserves the remaining cursor and releases iteration locals. In the
  [scheduler](../../examples/apps/generic-scheduler/src/main.mb), popping
  transfers an owned job. A generic `loop job in ready` would obscure
  whether the heap is drained. Keep explicit advances. Use an integer
  range for `step` or `reversed` when random access is available. A
  forward cursor cannot promise reversal without buffering. In either
  loop, `loop_counter` counts entries, independent of the cursor.

Keep shared algorithms in [J4](../roadmap.md#j--core-and-standard-library).

## Conversions and ownership

- **Conversions.** The [generic conversion example](../../examples/guide/src/generics.mb)
  selects `amount.Convert<i32>::convert()` or a float result from the
  same borrowed amount. Keeping this explicit preserves target selection
  and allows consuming or fallible alternatives. A constructor such as
  `Cache(sets, ways)` already covers construction from inputs.
- **Callable objects.** The [callback examples](../../examples/guide/src/functions.mb)
  accept named functions and closures with checked captures. A stateful
  cursor's `w.next()` makes its exclusive advance visible. A second
  interpretation of `w()` would need an access mode and collision rules
  with construction. Keep methods and closures.
- **Implicit copying.** [CSV scanning](../../examples/apps/csv/src/main.mb)
  snapshots a shared cursor with `cursor.copy()`. Duplicating an owned
  field on assignment could allocate and fail. Duplicating a host handle
  could create two owners for one close operation. Keep copies explicit.
- **Destructors.** A discarded scheduler job already releases its owned
  string on ordinary exits. A user callback could trap or reenter the
  host during cleanup. A trapped instance cannot run guest finalizers.
  Require host-side resource reclamation independent of guest callbacks.
- **Dereferencing.** [Box projections](../../examples/guide/src/collections.mb)
  retain the owner's loan. An arbitrary method returning an address would
  need a provenance contract that survives mutation and prevents stale
  references to relocated storage. Keep projection rules specific to Box.
- **Propagation.** The [owned error example](../../examples/guide/src/enums_outcomes.mb)
  transfers an error payload through `?`. Use `match` for other exit
  policies. A user conversion could fail while another payload and earlier
  arguments still need cleanup. Keep propagation restricted to the
  supported outcomes and options. Traps bypass guest recovery.

## Scalar pass comparison

Repeat the [baseline](#scalar-artifact-baseline) with each flag alone
and both together. Each cell gives Core Wasm / Component bytes with
`--strip`. Both engines returned 42 for every Core Wasm build.

| Body | Disabled | `--fold-constants` | `--dead-code` | Both |
| --- | ---: | ---: | ---: | ---: |
| `6 * 7` | 198 / 254 | 132 / 187 | 198 / 254 | 120 / 175 |
| `if true { 42 } else { 41 }` | 196 / 252 | 196 / 252 | 154 / 209 | 154 / 209 |
| `let n := 6; n * 7` | 210 / 266 | 210 / 266 | 210 / 266 | 210 / 266 |
| `if 6 * 7 == 42 { 42 } else { 41 }` | 291 / 347 | 222 / 278 | 291 / 347 | 154 / 209 |

The [scalar_pass_cost probe](../../crates/memobits-cli/tests/alloc_layer/measurement.rs)
runs the comparison in a 1,000-iteration loop, returning 6,000. Each
artifact has one function, no linear memory and no allocator. Fuel counts
are specific to each engine and build. A tight fuel budget can therefore
expire at a different point when the user selects passes.

| Selection | Bytes | Instructions | Wasmi fuel | Wasmtime fuel |
| --- | ---: | ---: | ---: | ---: |
| Disabled | 685 | 265 | 250164 | 192062 |
| Folding | 590 | 217 | 217499 | 160062 |
| Dead code | 685 | 265 | 250164 | 192062 |
| Both | 444 | 153 | 183465 | 140062 |

The [debug compiler probe](tools/compiler_baseline.py) samples each
selection after three warmups. A local Linux run pinned to one CPU on
a shared machine gave these ten-trial wall times in ms, including process
startup. Ranges include scheduling outliers.

| Project | Disabled median (range) | Both median (range) | Core bytes |
| --- | ---: | ---: | ---: |
| basics | 13.73 (12.41–88.53) | 17.26 (15.78–55.23) | 6232 → 6220 |
| csv | 103.50 (77.34–199.77) | 119.55 (80.98–152.04) | 8278 → 8278 |

Initial CSV trials spent 385 ms at the median with both flags. Repeated
whole-program checks dominated even without a rewrite. A read-only scan
now skips passes with no candidates. Actual rewrites still pay for the
clone and verification at every boundary. Median peak RSS stayed within
28–32 MiB rounded up. Keep both flags opt-in. The small size benefit on
basics and variable compiler cost do not justify a default change.
Use the [quiet runner](../../.github/workflows/compiler-probes.yml) for
raw compiler samples and warmed release execution measurements.

The [quiet run on 2ffad7c](https://github.com/mhmtsnmzkanly/memobits/actions/runs/50620068156)
measured CSV at 90.24 ms both with and without the passes. The basics
median rose from 11.04 to 17.14 ms for a 12-byte saving. In the release
loop above, warm Wasmi calls took 62.02 µs (61.89–63.92) disabled and
48.68 µs (48.67–48.70) with both. Wasmtime medians were 8.45 and 7.47 µs,
with overlapping ranges of 7.43–10.68 and 6.31–23.43 µs. The latter
outlier and small sample preclude a general native speed claim.

## Wasm temporaries and forward control flow

The [function emitter](../../crates/memobits-wasm/src/emit/function.rs)
omits the dispatcher loop and its entry and invalid-PC labels when the
table path starts at block zero and every edge goes forward. The proof
includes switch defaults and edges to block zero. The linear fallback for
large functions keeps its dispatcher. Primitive fields and address-taken
scalars use validated layout offsets on Wasm loads. Dynamic array indices
still follow their normal bounds checks.

The emitter classifies IR uses as unused, immediately consumed in the
same block, single but later, or multiple. It counts terminators and
unreachable uses. A primitive copy consumed by the next assignment to
a register or by a direct scalar return can bypass its temporary.
Source reads never move across calls, writes or cleanup.

The [local compactor](../../crates/memobits-wasm/src/emit/compact.rs)
still scans the final instructions because checked arithmetic, control
labels and cleanup introduce accesses that IR intervals do not describe.
A wasmparser visitor collects local accesses, control boundaries and
predicate events. The initial body has an empty declaration vector.
The emitter writes actual declarations once after allocation. Per-module
scratch vectors, four separate scalar slot pools and the reader's control
stack reuse capacity between functions. Contents reset on every use and
do not enter the body cache. Debug probes and functions with fewer than
two IR values skip compaction and emit their declarations directly.
A larger minimum can undo compaction when a prior pass removes one copy.
A temporary with just one adjacent set/get
pair can stay on the operand stack. A local can share a slot only if the
first access writes it, all accesses lie in one straight-line region,
and the preceding occupant of the same Wasm type has had its last use.
Parameters, source locals and internal control registers never share
slots. This changes engine locals, not guest frame allocation. Integer
predicates followed by an explicit zero test may use the inverse predicate.
Ordered float comparisons keep their original NaN behavior.

## Direct loop comparisons

`mb build --core --inline-comparisons` targets direct calls inside a small
control-flow cycle. The [selector](../../crates/memobits-compiler/src/passes/inline.rs)
looks for a path back to the call block within 64 edge visits. This
approximates repeated execution without collecting a profile. Up to 32
calls per program can become comparisons. Only single-block helpers that
compare two owned `i32` parameters in order and return the boolean qualify.
There is no body expansion, recursive application, new local or frame.
The caller keeps argument evaluation, source spans and the result ID.
Imports, indirect calls, recursive helpers and trapping bodies stay calls.
The backend can omit a helper only when no other use or export needs it.

The automatic planner also considers comparisons on pairs of owned
`u32`, `i64` and `u64` inputs. Saturating operations remain limited to
32-bit inputs. The automatic pass still requires an approved plan and
a bounded cycle. The explicit comparison flag retains its original scope.

The [comparison_pass_cost probe](../../crates/memobits-cli/tests/alloc_layer/measurement.rs)
counts indices below 42 over 1,000 iterations with a 4 KiB stack setting.
Both engines returned 42 with zero linear memory. The two unused parameter
locations disappear with the private helper. The [CLI test](../../crates/memobits-cli/tests/optimization.rs)
checks the output order and the location of a division failure in a
later argument.

| Selection | Core / Component bytes | Instructions | Functions | Wasmi fuel | Wasmtime fuel |
| --- | ---: | ---: | ---: | ---: | ---: |
| Disabled | 566 / 622 | 204 | 2 | 209248 | 153860 |
| Inlining | 500 / 556 | 180 | 1 | 188842 | 135860 |

The [debug compiler probe](tools/compiler_baseline.py) builds the same loop
under a different package name. In ten local trials after three warmups on
one Linux CPU, median time rose from 6.86 ms (6.30–7.59) to 8.51 ms
(7.31–11.43), including the extra validation. Median peak RSS was
27,408 and 27,468 KiB respectively. Keep this narrow pass opt-in. The
cost of validating the entire program for a single replacement still
matters for larger applications.

## Fixed array indices

The [fixed_index_pass_cost probe](../../crates/memobits-cli/tests/alloc_layer/measurement.rs)
adds the second element of an array to the first 1,000 times. Both engines
return 2,000 with one fixed page, one function and no memory growth. The
4 KiB stack and heap policy are identical.

| Selection | Core / Component bytes | Instructions | Wasmi fuel | Wasmtime fuel |
| --- | ---: | ---: | ---: | ---: |
| Disabled | 663 / 719 | 239 | 151742 | 131103 |
| `--fixed-indices` | 621 / 677 | 215 | 143444 | 123099 |

In ten [debug compiler trials](tools/compiler_baseline.py) on one Linux
CPU after three warmups, the median rose from 7.18 ms (6.18–8.03) to
8.59 ms (7.64–10.72). Median peak RSS rose from 27,328 to 27,520 KiB.
The proof and repeated validation cost outweigh a default change on
this small sample. Retain explicit selection.

## Copies, allocation and tail calls

**Copies.** `mb build --core --return-copies` can replace the final copy of
a primitive local with a direct read by the return. The copy must define
the final SSA ID and have exactly one use. There can be no intervening
instruction. Imports and functions with nonprimitive locals or values
are excluded. The [return_copy_pass_cost probe](../../crates/memobits-cli/tests/alloc_layer/measurement.rs)
calls an identity helper 1,000 times and returns 1,000. Both builds have
two functions and no linear memory.

| Selection | Core / Component bytes | Instructions | Wasmi fuel | Wasmtime fuel |
| --- | ---: | ---: | ---: | ---: |
| Disabled | 304 / 360 | 94 | 56387 | 54022 |
| Return forwarding | 300 / 356 | 92 | 54359 | 52022 |

The [cost-decline test](../../crates/memobits-cli/tests/optimizer.rs)
covers a larger function where the backend independently forwards the
last temporary. Explicit return forwarding must produce identical bytes
there. The table above measures the small-helper case after compaction.

An earlier [compiler probe](tools/compiler_baseline.py) measured 7.79 ms
(6.92–9.08) disabled and 7.82 ms (7.00–86.84) enabled in ten local debug
trials on one CPU after three warmups. Median peak RSS was 27,508 and
27,516 KiB. The scheduling outlier limits timing conclusions.

**Allocation.** A reservation with no escaping value can still fail.
The [resource tests](../../crates/memobits-cli/tests/optimization.rs)
reserve 65,536 bytes five times in separate lexical scopes. The block
header makes one fixed page insufficient. Two pages succeed only with
cleanup and reuse. Growable memory also succeeds. Keep allocations,
release points and owner copies until a rewrite proves the same behavior
at each cap. The [memory suite](../../crates/memobits-cli/tests/fw07_memory_stability.rs)
also checks bounded runs with owner transport and error paths.

**Tail calls.** With 4 KiB of guest stack, the tested tail-recursive
function holding a 64-element array returns 42 at depth two and traps at
depth 100. Reusing one frame would erase that failure. Retain the call
and stack accounting. Scalar-only recursion also needs an engine-stack
and fuel contract before changing its lowering.

The same resource tests run the combined flags against named library
exports and a Component, including the normalized entry name and both
Core engine paths. All passes remain opt-in.

### Warm execution sensitivity

Two release measurements of the same revision with three warmups and
ten trials each gave these medians in microseconds. Each pair compares
disabled and enabled on the same runner. Raw samples and ranges are in
the [first run](https://github.com/mhmtsnmzkanly/memobits/actions/runs/50622029950/attempts/1)
and [repeat](https://github.com/mhmtsnmzkanly/memobits/actions/runs/50622029950/attempts/2).

| Pass | Wasmi first | Wasmi repeat | Wasmtime first | Wasmtime repeat |
| --- | ---: | ---: | ---: | ---: |
| Loop comparisons | 63.95 → 49.74 | 64.45 → 49.76 | 9.23 → 6.30 | 9.59 → 6.81 |
| Fixed indices | 38.11 → 37.07 | 39.10 → 37.09 | 2.63 → 3.10 | 3.33 → 3.17 |
| Return copies | 41.86 → 40.25 | 42.30 → 40.77 | 5.68 → 5.25 | 5.28 → 5.94 |

The Wasmtime timing changes for fixed indices and return forwarding
reverse direction across runs. For example, the first fixed-index
baseline spans 2.06–4.20 µs and the candidate spans 2.04–3.91 µs.
This does not establish a repeatable wall-time improvement. Size and
fuel savings justify continued explicit selection only.
