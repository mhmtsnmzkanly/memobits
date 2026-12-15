# Core and collections

Plan, operation inventory and next steps for the Core operation set, the
allocation policy (MEM-01) and the List-backed collections. Replaces the former
`CORE_GOAL.md`, `core-inventory.md` and `HANDOFF.md` (2026-12-15). Read the
[execution plan](README.md), [progress ledger](progress.md) and
[verification gates](verification.md) with it. The [language rules](../../language/rules.md)
define current behavior and distinguish accepted directions from shipped
features. Use the [roadmap](../../roadmap.md#work-list) for task order.

## Implemented scope

The [operation inventory](#operation-inventory) tracks the first migration. The compiler
uses a typed Rust registry for 34 integer methods, 12 String methods and seven
built-ins. Core emits Wasm instructions during compilation. See the
[extension contract](../../../crates/memobits-core/README.md) for the split
between inline operations and specialized lowering. List storage helpers use the shared
descriptor. Core Lists support a reusable fixed pool under `allocator = "fixed"`,
including `List::with_capacity(n)` construction from an expected `List<T>`
type. The constructor delegates to checked reserve logic and initializes an
empty owner before reservation, so failure cannot publish a partial List.
`try_reserve(additional)` reports allocator refusal as `false` while preserving
the List's prior descriptor and contents. `try_push(value)` uses the same
reservation path and returns a rejected value in `Some` if capacity is refused.
Box payloads, owned closure environments and allocating String operations
also use the fixed pool when growth is disabled. Automatic sizing includes
reachable known List constructor requests, Box payloads and selected String
operations. It is not a bound on dynamic allocation or loop counts.
The [guide collections](../../../examples/guide/src/collections.mb) demonstrate
fallible operations on List-backed queues, integer sets and integer-keyed maps.
The compiler embeds the same source for direct use of `Queue<T>`, `IntSet`,
`IntMap<V>`, `Set<string>`, `Map<string, i32>`, `Set<i32>` and
`Map<i32, i32>` without a dependency declaration. See the
[Core examples](../../../examples/guide/src/core_collections.mb).
Existing List and Box imports stay valid. The explicit collections source
package also exports `KeyIdentity`, `KeySet<T>` and `KeyMap<K, V>`. A custom
key opts in with a stable `key_id() -> u32` projection; this is identity by
that integer, not general equality or hashing. `KeyMap.take` transfers and
removes an entry; `KeyMap.read` lends a stored value to a reader callback
without removing it. `KeyMap.update` lends it exclusively to a writer.
`EqSet` and `EqMap` compare borrowed keys using `KeyEquality`.
The [MEM-01 review](#mem-01-acceptance-review) records tested boundaries.
Platform namespaces remain open.

## Next steps

These step numbers match the original collection plan. Steps 1 through 4 have
local verification in the [ledger](progress.md) for scoped `KeyMap.read` and
`KeyMap.update`, loans of primitive projections, and destructuring and transfer of
`(record, string)` tuples, plus stable key equality. The table links implementation and verification evidence.

| Step | Work and completion evidence |
| --- | --- |
| 2. Mutable access | Implemented in [B13 step 2](progress.md#b13-step-2-scoped-mutation). The [guide](../../../examples/guide/src/collections.mb) and [fixed-pool tests](../../../crates/memobits-cli/tests/alloc_layer.rs) cover a writer receiving `share V`, missing keys, early return and later reuse. Primitive projection shares require an immediate argument. |
| 4. General equality | Implemented in [B13 step 4](progress.md#b13-step-4-general-equality). `KeyEquality` uses an associated `Other = Self` because `Self` in an interface declaration produces SE002. The [rules](../../language/rules.md) require a stable equivalence relation. Existing ID collections retain their API. |
| 5. Hashing | [Demand reviewed](#hashing-demand-decision). Deferred pending an application bottleneck. Define equal-key hash consistency, collision handling, load and growth limits. Force collisions, failed growth and deletion. Compare with current linear scans before adopting a table. |
| 6. Iteration | Implemented [scoped visits](../../../libraries/collections/README.md#visiting-entries-in-order). List and array loops copy copyable elements and lend other supported elements. The [exit tests](../../../crates/memobits-cli/tests/alloc_layer.rs) cover invalidation, early stop, break, return and cleanup. |
| 7. Ordering | Implemented [insertion order and FIFO](../../../examples/guide/src/core_collections.mb). Replacement preserves position, removal preserves relative order, reinsertion appends and capacity changes keep order. |
| 8. Measurement | See [B13 step 8](progress.md#b13-step-8-collection-measurements) for repeated release builds and same-instance execution in Wasmi and Wasmtime. |
| 9. MEM-01 acceptance | The [review](#mem-01-acceptance-review) covers source, bundled, external and component builds, including limits of automatic sizing. |

Tuples whose only heap owners are records, such as `(Note, i32)`, still
report TE017; admitting them needs an IR transport rule change.

### MEM-01 acceptance review

Evaluate [the queue](#queue) against the following observable checks.
The [measurement record](progress.md#b13-step-8-collection-measurements)
and [verification record](progress.md#b13-step-9-mem-01-verification)
give the tested revisions and commands.

| Criterion | Evidence and boundary |
| --- | --- |
| Allocation policy | [Language rules](../../language/rules.md#11-memory-and-platform-layers) distinguish growable memory from a bounded reusable pool. [Allocation tests](../../../crates/memobits-cli/tests/alloc_layer.rs) inspect the memory limits and instructions of Core programs and Components, including a program that needs no allocator. |
| Bounded sizing | The [estimator](../../../crates/memobits-wasm/src/lib.rs) walks reachable calls and closures from exports. It accounts for constant List capacity requests, boxes, recognized String sizes, allocator headers and size classes. Count an integer literal or named constant at each direct call if the callee passes the immutable parameter straight to `List::with_capacity`. This includes Queue and IntSet constructors. Unknown sizes use the minimum pool or an explicit page count. The tests cover an unreachable capacity request, a block crossing a page boundary, a large Box and a closure environment. This is an estimate of recognized requests. It does not bound arbitrary recursion, dynamic capacities or the number of live instances in a loop. |
| Refusal and reuse | The [allocation suite](../../../crates/memobits-cli/tests/alloc_layer.rs) checks trapping constructors, `try_reserve`, rejected queue elements, map pairs, duplicate sets and successful retries after pressure subsides. It repeats release of nested Lists, recursive boxes, heap text and callback temporaries in fixed pools. [Repeated calls](../../../crates/memobits-cli/tests/alloc_layer/measurement.rs) exercise both engines under a host limit. |
| Legacy access | The same suite checks unqualified List and Box, direct imports of both, qualified and grouped List imports, user names, embedded and explicit collection identities. |
| Source policy | [Fixed package tests](../../../crates/memobits-cli/tests/fixed_memory_packages.rs) check explicit conflicts for local and external source packages. An external source library inherits fixed memory from the root. Check page-count conflicts and agreement for both edge kinds. The scalar-only root has no memory section. Its List-using sidecar has fixed memory. The [package policy](../../language/package-dependencies.md) distinguishes auto-sized inline storage from an independently capped sidecar. |
| Binary transfers | The package suite checks String and nested List refusal on either side, repeated UTF-8 transfers, chunk boundaries, aggregate result cleanup, argument exits and error propagation. Inspect memory bounds and the absence of `memory.grow` in the root, embedded library and external sidecar. The [link check](../../../crates/memobits-cli/src/artifacts.rs) walks nested bundled packages and rejects growth in a fixed build. |
| Components and host limits | [Fixed List runs](../../../examples/topics/fixed-list/README.md) exercise source, standalone Wasm and Component execution. The allocation suite inspects nested Core code in the Component. With growth enabled it forces allocation refusal at one page and successful growth at two pages in a separate queue, set and map fixture on both engines. |

### Hashing demand decision

B13 step 5 is conditional. A search of tracked Memobits sources at
`948000b` found standard map and set consumers in the two guide modules
[collections](../../../examples/guide/src/collections.mb) and
[core_collections](../../../examples/guide/src/core_collections.mb).
The [LRU example](../../../examples/apps/lru-cache/README.md) uses its
own chained table for six `TagKey` routes with `u32` values, leaving
five after removal. The synthetic `Key64` and `i32` [comparison](progress.md#b13-step-5-hashing-demand)
shows a shorter median time for the chained table at 256 keys, but
adds 5,479 Wasm bytes and shows no speed advantage at five keys in this sample.
The example has no latency target and its table has no fallible growth API.
Keep the linear implementations until an application demonstrates a
bottleneck. No hash API or table ships in this step.

If that trigger is reached, benchmark a separate index over dense entries
against the same application traces. Require stable hashes over the key
equivalence class, so equal keys always hash alike. Resolve collisions
with full key equality. Bound probing to one traversal of the slots.
For a candidate open-addressing index, cap occupancy including tombstones
at three quarters. Rebuild to clear tombstones or double capacity using
checked arithmetic before exceeding that cap. Reserve all replacement
storage before moving owners. On refusal return the incoming owners and
leave live entries, index and capacity unchanged. Deletion must preserve
probe reachability. Gate adoption on tests with a constant hash, wraparound,
deletion within clusters, reinsertion, repeated replacement, failed growth
and retries in fixed and capped growable pools. Compare memory, code size
and timing for small and large cases before choosing a representation.

### Record-only tuple transport

A4 specifies internal by-value transport. It is a proposal for implementation,
not a change to the [current limits](../../language/known-limits.md#tuple-ownership-f39).
The [guide](../../../examples/guide/src/collections.mb) uses
`KeyMap<KeyedNote, i32>`. On a successful `take`, a caller should be able
to consume the pair with `let (key, count) := entry;` or pass it whole to
a helper. Today callers can inspect projections or retry a refused insertion
by moving the whole optional entry.

- Extend the tuple ownership test in
  [owner_model.rs](../../../crates/memobits-ir/src/owner_model.rs) so a
  nominal field admitted by `is_nominal_string_owner` counts as an owner.
  Keep the existing direct, array and enum cases. Apply the same test
  recursively to nested tuples, independently of their siblings. For
  `type Note { id: u32, note: string }`, this admits `(Note, i32)`,
  `(Note, Note)` and `((Note, i32), string)`. A scalar-only tuple still
  needs no heap cleanup.
- Check every owning field for transport eligibility separately. One
  admitted field cannot authorize an unsupported sibling. Share the rule
  with analysis through the type model. Track active type IDs across both
  tuple and nominal edges, reject malformed or cyclic inline definitions
  and allow repeated siblings. Keep nominal admission independent of the
  new tuple case so a record containing such a tuple gains no implicit
  eligibility. Preserve layout validation and the existing external ABI.
- Evaluate fields once in order. Move the complete owner into a parameter
  or return slot, or stage it once for extraction. Consume the source once.
  Use Read for each extraction until the final Consume. Bind each owner
  independently, keeping discarded owners on the ordinary local cleanup
  path. On return or scope exit release only live owners, with
  no end marker for a consumed tuple. Keep the current diagnostics for
  partial moves, active loans, reuse and unsupported shapes.

Before enabling this path, extend the
[analysis tests](../../../crates/memobits-analysis/tests/destructure.rs)
for owner markers, calls, returns and negative cases. Check malformed IR
independently in the IR and Wasm validators. Extend the
[fixed-pool tests](../../../crates/memobits-cli/tests/tuple_owned_temporaries.rs)
with repeated extraction, discards, replacement, early exits and both
`take` and refusal retry. Compare source and standalone Wasm under one
fixed page without growth, and add the successful example to the guide.

## Design direction

Memobits should provide one common `Core` operation set for ordinary programs.
It covers primitive values and arithmetic, conversions and comparisons,
strings and UTF-8, fixed arrays, slices and ranges, iteration, `Option` and
`Result`, formatting, hashing and collections. The exact supported API surface
must be inventoried before adding or moving operations. Keep compiler-owned
representations, ownership enforcement, layout, checked arithmetic, and unsafe
byte access in Rust until a separate proof and measurements justify a change.

Host-facing operations belong in explicit platform namespaces:

- `std::cli` for command-line programs, including console I/O, arguments,
  clocks, environment, files, and paths.
- `std::web` for web environments, initially browser-provided services such as
  DOM access, events, and web storage. Keep server support unspecified.

The [accepted host manifest design](../../language/rules.md#15-accepted-not-implemented)
uses explicit permissions. The current `alloc` switch governs guest memory
growth. It grants no host access. A host grant cannot turn on memory growth.

Core and platform support should share the same language checks and typed
contracts as user code, with narrowly audited compiler intrinsics where
necessary. Read-only literal and view operations can avoid allocation.
Owned string growth can use the allocator in either memory mode. Keep fixed
`array<T, N>` distinct from variable-length collections such as `List<T>`.

## Queue

The [operation inventory](#operation-inventory) and [archived baselines](progress-through-2026-12-14.md#historical-core-reference)
record the CORE-01 inventory, CORE-02 primitive pilot and initial CORE-03
migration. As further families move, trace each operation from resolution
and type checking through constant evaluation, ownership, typed IR and
Wasm emission. Preserve trap sites, evaluation order, diagnostics and
the separate user-defined `Add` path. Measure Wasm size and imports, and
introduce shared helpers only where they have measurable value.

- **MEM-01 — Allocation and growth policy.** The fixed reusable pool,
  embedded List-backed collections, migration diagnostics and fallible
  collection operations have regression coverage for static size estimates, rejected
  values, capacity guards, reuse, exhaustion and nested cleanup.
  With growth disabled require fixed memory and no memory.grow across source,
  bundled, external and component boundaries. With growth enabled respect
  host limits and test failed growth. The
  [package tests](../../../crates/memobits-cli/tests/fixed_memory_packages.rs)
  cover owned string transfers and conflicting source package settings.
  See the [acceptance review](#mem-01-acceptance-review) for limits.
- **CORE-04 — Remaining common APIs.** See the [family inventory](core-api-inventory.md) before adding math,
  checked numeric operations, conversions, comparisons, UTF-8 and character
  operations, text, slices, ranges, iterators, `Option`, `Result`, memory,
  formatting, hashing, search, sorting, deque, priority queue, string builder,
  and deterministic random operations. Split the work by API family and
  document tradeoffs. Keep host entropy in platform APIs, not Core.
- **STD-01 — Platform capability APIs.** Inventory and stage `std::cli` and
  `std::web` host operations behind explicit, independently granted
  capabilities. Start with application-backed console and clock needs, then
  consider arguments, entropy, environment, files, paths, and network. Verify
  denied capabilities fail clearly and permitted fixed-buffer console I/O
  remains usable. Gate each service on its host contract and application
  evidence.

## Verification rules

Run the [focused collection checks](#focused-verification) during development.
Use the [verification contract](verification.md) and each package's acceptance
criteria for closure. Record the tested revision and remaining gaps in the
[ledger](progress.md).

## Operation inventory

### Current integer path

All 34 integer method names are defined in the [registry](../../../crates/memobits-core/src/registry.rs).
The checker in [types.rs](../../../crates/memobits-analysis/src/types.rs)
selects a method after considering user extensions and records it in
`ExpressionFact.core_method`. The [static evaluator](../../../crates/memobits-analysis/src/constants.rs)
and [lowerer](../../../crates/memobits-analysis/src/lower.rs) consume that choice.
The evaluator uses the input width even if the expression returns u32.
All receivers are read as integer values. No method in this group allocates
guest memory or imports a host function.

| Family | Count | Result | Emission boundary |
| --- | ---: | --- | --- |
| Population, leading and trailing bit counts | 6 | u32 | Unary Core operation, [bit_count.rs](../../../crates/memobits-core/src/bit_count.rs) |
| Rotations | 2 | Receiver | Binary Core operation, [rotate.rs](../../../crates/memobits-core/src/rotate.rs) |
| Bitwise methods | 3 | Receiver | Binary Core operation shared with primitive operators, [lib.rs](../../../crates/memobits-core/src/lib.rs) |
| Wrapping | 6 | Receiver | Unary and binary Core operations in [wrapping.rs](../../../crates/memobits-core/src/wrapping.rs) |
| Saturating | 3 | Receiver | Typed arithmetic in [overflow.rs](../../../crates/memobits-core/src/overflow.rs) |
| Checked | 8 | Optional receiver | Core emits flag and payload, [numerics.rs](../../../crates/memobits-wasm/src/numerics.rs) stores them |
| Overflowing | 4 | Receiver and flag | Tuple construction and flag calculation during lowering |
| Absolute value and power | 2 | Receiver | Core emits checks, backend supplies trap locations |

The IR verifier rejects malformed inline receivers, argument counts, operand
types and result types. The backend only sees typed operation identities.
Primitive 8-, 16- and 32-bit addition, subtraction and multiplication use
[arithmetic.rs](../../../crates/memobits-core/src/arithmetic.rs) to widen
operands and check bounds. Source-located traps remain backend callbacks.
The separate 64-bit, float and nominal operator paths retain their behavior.

### String operations

The [String catalog](../../../crates/memobits-core/src/string.rs) covers
12 methods. Analysis resolves a name once, respects extension precedence,
and records the selected String operation after separating `List.len()`.
Lowering keeps temporary owners live until the read completes. It keeps a
loan on the named source of a view. The explicit concatenation destination
and mutation paths stay in analysis.

The [descriptor](../../../crates/memobits-core/src/string_descriptor.rs)
defines Wasm32 address, UTF-8 byte length and allocation header fields.
`StringLen` reads the second field. A literal has a zero allocation header.
`concat`, `push_str`, `slice`, `to_utf8_string` and runtime string
interpolation allocate from the guest heap in both memory modes. With
`allocator = "fixed"`, they use the fixed reusable pool and trap on
exhaustion; they do not emit `memory.grow`. The host interface and memory
limits are unchanged.

The [fixed pool estimator](../../../crates/memobits-wasm/src/fixed_string_sizes.rs)
uses UTF-8 byte ranges for known text. For an append or concatenation it
retains the byte length without materializing the result. Zero and the
total length are always scalar boundaries, so a full slice adds a separate
allocation. Interior boundaries on unknown text are not inferred.

### List operations

The [common descriptor](../../../crates/memobits-core/src/descriptor.rs)
uses the same field offsets for String and List. A List counts elements.
[Core List helpers](../../../crates/memobits-core/src/list_descriptor.rs)
emit initialization, length, capacity, slot append, reserve and shrink.
Capacity uses the allocation size divided by the element width, or the
length for zero-width elements. An empty unallocated owner has zero capacity.

[Module encoding](../../../crates/memobits-wasm/src/module_encode.rs)
supplies allocation and release function indices, header size, the capacity
reader and the address-space ceiling. It includes helpers only when needed.
The allocator, runtime memory limits, element ownership and cleanup remain
in their existing layers. Core Lists work without imports and retain legacy imports. Fixed-mode
modules reserve a bounded reusable pool when needed. See the
[fixed List example](../../../examples/topics/fixed-list/README.md).

### List-backed Core collections

The resolver makes [embedded collection types](../../../examples/guide/src/core_collections.mb)
available on demand. The [explicit source dependency](../../../examples/guide/src/collections.mb)
uses the same implementation. Both paths use ordinary type checking and
method resolution. No extra host imports are required.

In the [source package](../../../libraries/collections/README.md),
`Set<i32>` and `Map<i32, i32>` use `new_i32()` and `with_capacity_i32(n)`.
Other variants use `new()` and `with_capacity(n)`. Separate names avoid
ME005 and preserve type inference for existing text constructors. Capacity
constructors delegate to `List::with_capacity(n)` and start empty. For
recoverable failure, use the matching empty constructor and `try_reserve(n)`.
Text keys compare exact UTF-8 bytes without normalization.

| Type | Representation and lookup | Refusal and ownership |
| --- | --- | --- |
| `IntMap<V>` | List of entries, linear `u32` key comparison | Replace in place. Reserve before constructing a new entry so refusal returns the original value. |
| `KeyMap<K, V>` (source dependency) | Scan `KeyIdentity` IDs; `contains`, `take` and `remove` borrow the query | Keep the original key on replacement. `try_put` returns both incoming owners on refusal; `try_insert_entry` retries that pair. `take` removes and returns the stored pair. `read` lends a stored value to a reader callback. `update` lends it exclusively for one writer call. |
| `EqSet<T>`, `EqMap<K, V>` (source dependency) | Scan with `KeyEquality.key_eq` on borrowed keys of the same type | Match the corresponding ID collections for replacement, refusal, retry and transfer. |
| `KeySet<T>` (source dependency) | Compare stable `u32` identities from `KeyIdentity`; lookup and removal borrow a query | Duplicate insertion retains the first record. Refusal returns the incoming record. |
| `Map<i32, i32>` | Linear search by signed integer equality | Replace in place. Refusal returns the integer value. |
| `Set<i32>` | Linear search by signed integer equality | Duplicate insertion returns `Some(false)`. Refusal returns `None`. |
| `Map<string, i32>` | Linear search with a borrowed string | Replace only the integer on a match. Return the incoming key on reserve refusal. |
| `Set<string>` | Linear search with a borrowed string | A duplicate consumes the incoming string. Only refusal returns it to the caller. |
| `IntSet` | List of distinct `u32` values, linear comparison | Check for duplicates before trying to append. Refusal is distinct from a duplicate. |
| `Queue<T>` | List in insertion order, remove at index zero | Forward `try_push` to return an unconsumed owner on refusal. |

The [one-page test](../../../crates/memobits-cli/tests/alloc_layer.rs)
fills the queue and both integer collections in sequence, reusing released storage. The
[host-limit test](../../../crates/memobits-wasm/tests/stack.rs) exercises
both outcomes of a nested List insertion with the same growable Wasm.
The package specializes the copying `get_or` helper for `IntMap<i32>`.
A generic field read by value would reject `IntMap<string>` with TE022
even when lookup is unused. The one-page test returns rejected owned text
and replaces a value 4,096 times without reserving another slot.

`KeyMap.try_insert_entry` takes the option returned by `try_put`. Passing
`None` does nothing. Refusal or an intervening conflict returns the pending
pair to the caller. All current maps and sets use linear scans. The
[collection plan](#next-steps) links measurements and MEM-01 evidence.

### Other boundaries

- The [intrinsic catalog](../../../crates/memobits-core/src/intrinsics.rs)
  defines seven built-ins shared by syntax and analysis. The type checker
  retains specialized ownership and type rules. Core emits the Unicode
  scalar check for `char::from_u32`. The backend writes the validity tag
  and payload for `InstructionKind::CharFromU32`.
- Growth is selected through `CompileOptions.fixed_heap_pages`. The default
  is `None`. Rust callers using struct literals must supply this field or
  use `..Default::default()`. Existing element ownership checks remain in
  analysis. No new platform namespaces are enabled.

### Regression references

- [G6 numerical tests](../../../crates/memobits-cli/tests/g6_numerics.rs)
  cover widths, signedness, evaluation order, diagnostics and static checks.
- [Backend tests](../../../crates/memobits-wasm/tests/backend.rs) and
  [trap reports](../../../crates/memobits-cli/tests/trap_reports_cli.rs)
  check runtime overflow and diagnostic locations.
- [Guide](../../../examples/guide/src/numbers.mb) exercises the public syntax.

### Rust integration changes

The internal IR now carries typed Core operations. Rust consumers matching
former per-method enum variants need to match the Core, Checked or Saturating
variants instead. The syntax numeric module re-exports its previous public
functions, including `rotate` and `bit_count`. Guest imports do not change.

## Collection reference

- The [resolver](../../../crates/memobits-resolve/src/lib.rs) and
  [loader](../../../crates/memobits-resolve/src/loader.rs) embed the
  [library source](../../../libraries/collections/src/api.mb). Rebuild the
  CLI after library edits. Only the prefix before the embedded Core end
  marker belongs to the virtual module. Keep source-only definitions below
  that boundary. Embedded and imported versions of the same type
  have distinct identities. Keep them separate at module boundaries.
- To use either key interface or its associated maps and sets, declare a
  [source dependency](../../../examples/guide/project.toml), import the package
  for methods and select names as shown in the
  [guide](../../../examples/guide/src/collections.mb). Check
  [package validation](../../../crates/memobits-project/src/graph.rs) and
  [its tests](../../../crates/memobits-project/src/tests.rs) for restrictions
  on public interface exports.
- For ownership changes, check [lowering](../../../crates/memobits-analysis/src/lower.rs),
  [typed IR](../typed-ir.md) and [ownership validation](../../../crates/memobits-ownership/README.md).
  Register each hidden owner exactly once.

### Focused verification

From the repository root with the default Cargo target directory, check
the guide's collection operations and the fixed-pool ownership tests.

```sh
cargo build --locked -j2 -p memobits-cli
target/debug/mb test --project examples/guide/project.toml collections::
cargo test --locked -j2 -p memobits-cli --test alloc_layer
```

Use the [archived collection history and pilot measurements](progress-through-2026-12-14.md#historical-core-reference)
to reproduce earlier comparisons. Run the [full checks](verification.md#local-and-ci-checks)
against the current revision before reporting verification.
