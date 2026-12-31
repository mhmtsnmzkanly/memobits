# Common Core API inventory

Core lives in [memobits-core](../../crates/memobits-core/README.md).
The tables distinguish available operations from design questions. The [language reference](../language/builtins-and-stdlib.md)
specifies current signatures. Examples illustrate demand and alternatives.
They do not add names to the prelude.
See [Core receiver coverage](core-receivers.md) for receiver forms and regression tests.

## Numbers and text

| Family | Available now | Decision before expansion |
| --- | --- | --- |
| Math | Integer `abs` on signed values and `pow`. Float absolute value, square root, rounding and classification for both widths. [Matrix LU](../../examples/apps/matrix-lu/src/lu.mb) uses floating-point arithmetic. | See [float rules](../language/rules.md#4-numbers-and-text). Transcendental functions still require an accuracy contract. |
| Checked arithmetic | [34 integer methods](#current-integer-path) include checked shifts, negation and division, wrapping, saturation and overflow flags. | Distinguish an optional result from a trapping operator. Check widths and constant evaluation together. |
| Conversions | Explicit `as`, `byte.to_u32()` on a `u8` and `char::from_u32`. | Define failure for out-of-range input and lossy float conversion before adding more fallible forms. |
| Comparison | Primitive operators, `core::ops` interfaces and source key equality. | Sorting needs an ordering contract. A partial order alone does not resolve unordered float pairs. |
| UTF-8 | Byte-array validation, copying and views, byte offsets and character boundaries. The checked view writes status and range-relative offsets into a shared record. | Keep invalid offsets distinct from allocation failure. Preserve zero-copy loans. See the [checked view guide](../../examples/guide/src/text.mb). |
| Characters | Scalar literals, conversion, string iteration and scalar reads. | [Unicode](../../crates/memobits-core/unicode/README.md) offers opt-in full case conversion and folding. A single scalar can expand. |
| Text | [String methods](#string-operations) include `starts_with`, `ends_with`, `split_next`, `view` and `slice`. | State empty-pattern and boundary semantics for each new operation. |
| Formatting | [Interpolation](../../examples/guide/src/text.mb) accepts expressions and format specifications. | A formatter writing into a fixed buffer needs a truncation or failure policy and UTF-8 boundary checks. |
| String builder | `try_push_str` handles refused growth while `push_str`, `concat` and interpolation can trap. | Measure repeated growth and peak pages before adding another owner type. Compare a caller-provided buffer. |

## Traversal, outcomes and storage

[Static files](../language/static-resources.md) use compiler intrinsics.
Use `EmbeddedBytes` for immutable resource data and `EmbeddedByteView` for checked ranges and transfers. A `ByteView<N>` instead
stores offsets into a separately supplied array. Its checked `slice` takes
relative endpoints and `is_empty` recognizes coincident endpoints.

| Family | Available now | Decision before expansion |
| --- | --- | --- |
| Slices | UTF-8 string views and [byte windows](../../crates/memobits-core/byte-io.md) with checked offsets. | General slices need lifetime, mutation and overlap rules. The view borrows the array on each operation. |
| Ranges | [Range values and loops](../../examples/guide/src/numbers.mb), inclusive bounds, steps and reversal. | Preserve endpoint and overflow rules when composing traversals. |
| Iterators | `loop`, List comprehensions and [ordered visits](../../crates/memobits-core/collections.md). | Compare scoped callbacks with stateful cursors before permitting a loan to escape a step. |
| Option | `T?`, matching, propagation, lazy `??`, `is_some` and `is_none`. | Portable map and chaining functions consume the option. `option_to_result` evaluates the error eagerly. `option_or_else` builds it only on absence. |
| Result | `T ! E`, optional success, `try`, propagation and predicates. | Portable combinators convert errors, attach locations and chain successes or recover failures. Unselected callbacks do not run. |
| Memory | [Fixed pools and growable storage](#mem-01-acceptance-review), fallible List operations, `Box` and explicit ownership. | Measure refusal, retained pages and release order on the same instance. Keep raw allocation private. |

## Algorithms and data structures

The [portable package](../../crates/memobits-core/portable/README.md) uses
the existing bundled source dependency mechanism. The application chooses
its alias. Generic algorithms are specialized for their callers.
[Collection report](../../examples/apps/collection-report/README.md)
exercises owned values, comparison callbacks and stable ordering.


| Family | Available now | Decision before expansion |
| --- | --- | --- |
| Hashing | Linear equality maps and sets, plus an [application table](../../examples/apps/lru-cache/src/hashmap.mb). | Use the [portable hash tables](../development/hash-table.md) for an explicit key policy and unordered bulk operations. |
| Search | String `find`, `contains` and `index_of` on numeric or bool arrays and non-Unit primitive Lists, key lookup. | The portable package provides lower bounds and first-equal binary search on sorted lists. |
| Sorting | The portable package provides in-place stable insertion sort and consuming stable merge. | Compare stable and in-place costs, comparator access and movement of owners. |
| Deque | FIFO Queue and a [bounded application ring](../../examples/apps/generic-scheduler/src/ring.mb). The Queue retains List storage after [measurement](queue-measurements.md) and a [segmented storage trial](segmented-storage.md). | A general deque needs contracts for both ends, empty behavior and ownership on capacity refusal. |
| Priority queue | [Scheduler heap](../../examples/apps/generic-scheduler/src/heap.mb) uses a local ranking interface. | Define tie order and comparator requirements before sharing it across applications. |
| Deterministic random | [Seeded generators](../../examples/cryptography/libraries/random/src/rng.mb) and [repeatability tests](../../examples/cryptography/libraries/random/src/props.mb). | A public generator fixes the algorithm, seed mapping and stream vectors. Entropy belongs to a separately granted platform service. |

## Follow-up criteria

Identify a concrete consumer before extending Rust Core. Compare the example
and the shared version on identical inputs, and record size, time and
allocation costs under the [verification contract](verification.md).
A change to language semantics needs an owner decision. A physical library loader needs
a [separate owner decision](../roadmap.md#compiler-decision-gates).

The first shared consumer is [integer folding](../../crates/memobits-compiler/src/passes/scalar.rs).
It uses the same checked Core evaluator as source constants for addition,
subtraction, multiplication, division and remainder. Validate both operands
against their declared integer kind before evaluation. Mixed types,
floating point and user operators stay outside this path. The optional
pass requires no guest allocator or host import. [Width tests](../../crates/memobits-cli/tests/optimization.rs)
compare default and optimized Wasm with maximum literals at every width.
For a size check, use `fn main() -> i32 { (6u8 * 7u8) as i32 }`,
substituting each integer suffix on both operands. With `mb build --core --strip`,
the disabled artifacts ranged from 183 to 238 bytes. Adding
`--fold-constants --dead-code` produced 126 bytes through 32 bits
and 127 for the two 64-bit types. Wasmi and Wasmtime returned 42 for all
sixteen artifacts. This measures output size only.

Prioritize other candidates only where a caller shows a concrete gap.
For new [portable APIs](#algorithms-and-data-structures), specify ordering,
capacity and error handling before registration.

### Hashing demand decision

Keep the Core equality map linear. [Index measurements](research.md#index-measurements)
show a benefit at larger sizes with distributed keys, higher costs under
collisions and different tradeoffs at five keys. [Cargo index](../../examples/apps/cargo-index/README.md)
uses a separate source table with a directory, dense entries and explicit
refusal. This preserves the embedded map contract.

For a future open-addressing alternative, benchmark a separate index over dense entries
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

Internal calls support tuples whose only owners are admitted records. The
[guide](../../examples/guide/src/collections.mb) checks that a
`KeyMap<KeyedNote, i32>` entry returned by `take` can be split into
its stored key and count. The following invariants apply.

- Use the tuple ownership test in
  [owner_model.rs](../../crates/memobits-ir/src/owner_model.rs) so a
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
  and allow repeated siblings. Check each enclosing record independently.
  A tuple can supply its only live owner when all fields are admissible,
  including plain arrays or nested owner arrays. See the [mixed owner
  report](../development/owners.md). Layout and external ABI checks remain separate.
- Evaluate fields once in order. Move the complete owner into a parameter
  or return slot, or stage it once for extraction. Consume the source once.
  Use Read for each extraction until the final Consume. Bind each owner
  independently, keeping discarded owners on the ordinary local cleanup
  path. On return or scope exit release only live owners, with
  no end marker for a consumed tuple. Keep the current diagnostics for
  partial moves, active loans, reuse and unsupported shapes.

The [analysis tests](../../crates/memobits-analysis/tests/destructure.rs)
check cleanup markers, extraction modes, invalid cycles and unsupported
siblings. The [fixed-pool tests](../../crates/memobits-cli/tests/tuple_owned_temporaries.rs)
compare source and standalone Wasm under a one-page fixed heap, including
replacement, early exits, take and retry after refused growth.

### MEM-01 acceptance review

| Criterion | Evidence and boundary |
| --- | --- |
| Allocation policy | [Language rules](../language/rules.md#11-memory-and-platform-layers) distinguish growable memory from a bounded reusable pool. [Allocation tests](../../crates/memobits-cli/tests/alloc_layer.rs) inspect the memory limits and instructions of Core programs and Components, including a program that needs no allocator. |
| Bounded sizing | The [estimator](../../crates/memobits-wasm/src/lib.rs) walks reachable calls and closures from exports. It accounts for constant List capacity requests, boxes, recognized String sizes, allocator headers and size classes. Count integer literals and named constants through direct calls and immutable parameter forwarding to `List::with_capacity`. The analysis cuts cycles and bounds forwarding work. See [dense storage research](dense-storage-research.md#fixed-heap-estimation). This includes Queue and IntSet constructors. Unknown sizes use the minimum pool or an explicit page count. The tests cover an unreachable capacity request, a block crossing a page boundary, a large Box and a closure environment. This is an estimate of recognized requests. It does not bound arbitrary recursion, dynamic capacities or the number of live instances in a loop. |
| Refusal and reuse | The [allocation suite](../../crates/memobits-cli/tests/alloc_layer.rs) checks trapping constructors, `try_reserve`, rejected queue elements, map pairs, duplicate sets and successful retries after pressure subsides. It repeats release of nested Lists, recursive boxes, heap text and callback temporaries in fixed pools. [Repeated calls](../../crates/memobits-cli/tests/alloc_layer/measurement.rs) exercise both engines under a host limit. |
| Legacy access | The same suite checks unqualified List and Box, direct imports of both, qualified and grouped List imports, user names, Core and explicit collection identities. |
| Source policy | [Fixed package tests](../../crates/memobits-cli/tests/fixed_memory_packages.rs) check explicit conflicts for local and external source packages. An external source library inherits fixed memory from the root. Check page-count conflicts and agreement for both edge kinds. The scalar-only root has no memory section. Its List-using sidecar has fixed memory. The [package policy](../language/package-dependencies.md) distinguishes auto-sized inline storage from an independently capped sidecar. |
| Binary transfers | The package suite checks String and nested List refusal on either side, repeated UTF-8 transfers, chunk boundaries, aggregate result cleanup, argument exits and error propagation. Inspect memory bounds and the absence of `memory.grow` in the root, embedded library and external sidecar. The [link check](../../crates/memobits-cli/src/artifacts.rs) walks nested bundled packages and rejects growth in a fixed build. |
| Components and host limits | [Fixed List runs](../../examples/topics/fixed-list/README.md) exercise source, standalone Wasm and Component execution. The allocation suite inspects nested Core code in the Component. With growth enabled it forces allocation refusal at one page and successful growth at two pages in a separate queue, set and map fixture on both engines. |

## Operation inventory

### Current integer path

All 34 integer method names are defined in the [registry](../../crates/memobits-core/src/registry.rs).
The checker in [types.rs](../../crates/memobits-analysis/src/types.rs)
selects a method after considering user extensions and records it in
`ExpressionFact.core_method`. The [static evaluator](../../crates/memobits-analysis/src/constants.rs)
and [lowerer](../../crates/memobits-analysis/src/lower.rs) consume that choice.
The evaluator uses the input width even if the expression returns u32.
All receivers are read as integer values. No method in this group allocates
guest memory or imports a host function.

| Family | Count | Result | Emission boundary |
| --- | ---: | --- | --- |
| Population, leading and trailing bit counts | 6 | u32 | Unary Core operation, [bit_count.rs](../../crates/memobits-core/src/bit_count.rs) |
| Rotations | 2 | Receiver | Binary Core operation, [rotate.rs](../../crates/memobits-core/src/rotate.rs) |
| Bitwise methods | 3 | Receiver | Binary Core operation shared with primitive operators, [lib.rs](../../crates/memobits-core/src/lib.rs) |
| Wrapping | 6 | Receiver | Unary and binary Core operations in [wrapping.rs](../../crates/memobits-core/src/wrapping.rs) |
| Saturating | 3 | Receiver | Typed arithmetic in [overflow.rs](../../crates/memobits-core/src/overflow.rs) |
| Checked | 8 | Optional receiver | Core emits flag and payload, [numerics.rs](../../crates/memobits-wasm/src/numerics.rs) stores them |
| Overflowing | 4 | Receiver and flag | Tuple construction and flag calculation during lowering |
| Absolute value and power | 2 | Receiver | Core emits checks, backend supplies trap locations |

The IR verifier rejects malformed inline receivers, argument counts, operand
types and result types. The backend only sees typed operation identities.
Primitive 8-, 16- and 32-bit addition, subtraction and multiplication use
[arithmetic.rs](../../crates/memobits-core/src/arithmetic.rs) to widen
operands and check bounds. Source-located traps remain backend callbacks.
The separate 64-bit, float and nominal operator paths retain their behavior.

### String operations

The [String catalog](../../crates/memobits-core/src/string.rs) covers
12 methods. Analysis resolves a name once, respects extension precedence,
and records the selected String operation after separating `List.len()`.
Lowering keeps temporary owners live until the read completes. It keeps a
loan on the named source of a view. The explicit concatenation destination
and mutation paths stay in analysis.

The [descriptor](../../crates/memobits-core/src/string_descriptor.rs)
defines Wasm32 address, UTF-8 byte length and allocation header fields.
`StringLen` reads the second field. A literal has a zero allocation header.
`concat`, `push_str`, `slice`, `to_utf8_string` and runtime string
interpolation allocate from the guest heap in both memory modes. With
`allocator = "fixed"`, they use the fixed reusable pool and trap on
exhaustion. Fixed allocations never grow linear memory. `try_push_str`
returns the existing append helper's success flag instead of trapping.
The checker records which result is required. IR validation requires a
boolean destination when present. Both calls use the same sizing bound.
The host interface and memory limits are unchanged.

The [fixed pool estimator](../../crates/memobits-wasm/src/fixed_string_sizes.rs)
uses UTF-8 byte ranges for known text. For an append or concatenation it
retains the byte length without materializing the result. Zero and the
total length are always scalar boundaries, so a full slice adds a separate
allocation. Interior boundaries on unknown text are not inferred.

### List operations

The [common descriptor](../../crates/memobits-core/src/descriptor.rs)
uses the same field offsets for String and List. A List counts elements.
[Core List helpers](../../crates/memobits-core/src/list_descriptor.rs)
emit initialization, length, capacity, slot append, reserve and shrink.
Capacity uses the allocation size divided by the element width, or the
length for zero-width elements. An empty unallocated owner has zero capacity.

[Module encoding](../../crates/memobits-wasm/src/module_encode.rs)
supplies allocation and release function indices, header size, the capacity
reader and the address-space ceiling. It includes helpers only when needed.
The allocator, runtime memory limits, element ownership and cleanup remain
in their existing layers. Core Lists work without imports and retain legacy imports. Fixed-mode
modules reserve a bounded reusable pool when needed. See the
[fixed List example](../../examples/topics/fixed-list/README.md).

### List-backed Core collections

The resolver loads [Core collections](../../crates/memobits-core/collections.md)
on demand. The Rust implementation shares storage operations across families
and selects the comparison and refusal behavior for each key policy.
No extra host imports are required.

`Set<i32>` and `Map<i32, i32>` use `new_i32()` and `with_capacity_i32(n)`.
Other variants use `new()` and `with_capacity(n)`. Separate names avoid
ME005 and preserve type inference for existing text constructors. Capacity
constructors delegate to `List::with_capacity(n)` and start empty. For
recoverable failure, use the matching empty constructor and `try_reserve(n)`.
Text keys compare exact UTF-8 bytes without normalization.

| Type | Representation and lookup | Refusal and ownership |
| --- | --- | --- |
| `IntMap<V>` | List of entries, linear `u32` key comparison | Replace in place. Reserve before constructing a new entry so refusal returns the original value. |
| `KeyMap<K, V>` | Scan `KeyIdentity` IDs; `contains`, `take` and `remove` borrow the query | Keep the original key on replacement. `try_put` returns both incoming owners on refusal; `try_insert_entry` retries that pair. `take` removes and returns the stored pair. `read` lends a stored value to a reader callback. `update` lends it exclusively for one writer call. |
| `EqSet<T>`, `EqMap<K, V>` | Scan with `KeyEquality.key_eq` on borrowed keys of the same type | Match the corresponding ID collections for replacement, refusal, retry and transfer. |
| `KeySet<T>` | Compare stable `u32` identities from `KeyIdentity`; lookup and removal borrow a query | Duplicate insertion retains the first record. Refusal returns the incoming record. |
| `Map<i32, i32>` | Linear search by signed integer equality | Replace in place. Refusal returns the integer value. |
| `Set<i32>` | Linear search by signed integer equality | Duplicate insertion returns `Some(false)`. Refusal returns `None`. |
| `Map<string, i32>` | Linear search with a borrowed string | Replace only the integer on a match. Return the incoming key on reserve refusal. |
| `Set<string>` | Linear search with a borrowed string | A duplicate consumes the incoming string. Only refusal returns it to the caller. |
| `IntSet` | List of distinct `u32` values, linear comparison | Check for duplicates before trying to append. Refusal is distinct from a duplicate. |
| `Queue<T>` | List in insertion order, remove at index zero | Forward `try_push` to return an unconsumed owner on refusal. |

The [one-page test](../../crates/memobits-cli/tests/alloc_layer.rs)
fills the queue and both integer collections in sequence, reusing released storage. The
[host-limit test](../../crates/memobits-wasm/tests/stack.rs) exercises
both outcomes of a nested List insertion with the same growable Wasm.
The package specializes the copying `get_or` helper for `IntMap<i32>`.
All `IntMap<V>` values also expose `read` and `update` through the
same scoped callback generation as custom-key maps. A hit requires one
linear scan and lends the stored value. A miss skips the callback.
The map remains loaned throughout the call. Mutations are not rolled back
automatically; a checked update should validate before writing.
A generic field read by value would reject `IntMap<string>` with TE022
even when lookup is unused. The one-page test returns rejected owned text
and replaces a value 4,096 times without reserving another slot.

`KeyMap.try_insert_entry` takes the option returned by `try_put`. Passing
`None` does nothing. Refusal or an intervening conflict returns the pending
pair to the caller. All current maps and sets use linear scans. The
[research summary](research.md#collections) covers lookup and FIFO costs.

### Other boundaries

- The [intrinsic catalog](../../crates/memobits-core/src/intrinsics.rs)
  defines seven built-ins shared by syntax and analysis. The type checker
  retains specialized ownership and type rules. Core emits the Unicode
  scalar check for `char::from_u32`. The backend writes the validity tag
  and payload for `InstructionKind::CharFromU32`.
- Growth is selected through `CompileOptions.fixed_heap_pages`. The default
  is `None`. Rust callers using struct literals must supply this field or
  use `..Default::default()`. Existing element ownership checks remain in
  analysis. No new platform namespaces are enabled.

### Regression references

- [G6 numerical tests](../../crates/memobits-cli/tests/g6_numerics.rs)
  cover widths, signedness, evaluation order, diagnostics and static checks.
- [Backend tests](../../crates/memobits-wasm/tests/backend.rs) and
  [trap reports](../../crates/memobits-cli/tests/trap_reports_cli.rs)
  check runtime overflow and diagnostic locations.
- [Guide](../../examples/guide/src/numbers.mb) exercises the public syntax.

## Portable application contracts

See the [V3 application checks](../development/core.md) for streaming JSON,
binary data, contextual errors, case conversion, grouped table operations,
UTC and statistics. The following earlier probes retain their local codecs.

The [portable tests](../../crates/memobits-cli/tests/portable.rs) build
isolated callers of the same source modules as the applications. They run
on Wasmi and Wasmtime with a one-page fixed heap and with growth allowed.
Use `cargo test --locked -p memobits-cli --test portable -- --nocapture`.
Local sizes include the probe entry and metadata. They describe the
complete artifact, not an incremental cost per API.

| Caller | Fixed / growable bytes | Decision |
| --- | ---: | --- |
| [Cron calendar](../../examples/apps/cron/src/calendar.mb) | 3999 / 3997 | Keep Gregorian arithmetic independent of time zones, clocks and scheduling policy. Check dates before table access. Reduce the year to a 400-year cycle for weekday calculations. |
| [Base64](../../examples/cryptography/libraries/encoding/src/base64.mb) | 12063 / 12061 | Use caller storage and reject noncanonical padding. The test fixture's 64-byte limit and whole-input staging do not yet serve streaming callers. |
| [Scheduler map and fold](../../examples/apps/generic-scheduler/src/algo.mb) | 4081 / 4096 | Generic functions already handle the tested scalar workload. A shared API needs owner-safe traversal and explicit allocation refusal. |
| [JSON response field](../../crates/memobits-cli/tests/fixtures/portable/json.mb) | 8814 / 8829 | A bounded two-pass writer escapes controls and preserves UTF-8. It preflights capacity so failure preserves the previous field. |

The Rust JSON decoder compares the produced string to all 32 control
characters followed by a quote, backslash and multibyte text. Console
output belongs to the harness. The writer has no host call. This covers
a response field only. A document parser would also need depth, number,
duplicate-key and malformed-input contracts. Keep these application
choices outside compiler-owned Core until another caller can share the
same semantics and resource limits.

## Shared algorithms

The [Series prototype](../../crates/memobits-cli/tests/fixtures/alloc_layer/series.mb)
shares search, fused filter/map, fold and stable insertion sort across
`List<i32>` and a fixed-array window. Compare the
[direct loops](../../crates/memobits-cli/tests/fixtures/alloc_layer/series_loop.mb)
with the same assertions. Each pair below gives direct then shared results
for the whole checked program with a two-page fixed memory.

| Input | Wasm bytes | Wasmtime fuel | wasmi fuel |
| --- | ---: | ---: | ---: |
| List | 4478 / 5847 | 7898 / 6733 | 40560 / 46128 |
| Array / Window | 4181 / 5845 | 7141 / 6150 | 37698 / 45392 |

Starting with one page and allowing two adds 26 bytes and 182 wasmi fuel
in each case. Wasmtime fuel stays unchanged. Compare fuel only within an
engine. In the [release probe](https://github.com/mhmtsnmzkanly/memobits/actions/runs/50624447802),
fixed-memory Wasmtime warm medians rose from 500.5 to 801 ns for the list
and 356 to 590.5 ns for the array/window. Wasmi medians rose from 4872.5
to 4977.5 ns and 3906 to 4887.5 ns respectively. The measurements include checks and cannot isolate callback time.

Search stops before a deliberately trapping later item. Fold and sort
need no intermediate list. Fusing the callbacks requires one destination
and reserves the full input length even if most elements will be discarded.
The fixed-pool test rejects 65536 elements before reading any item and
preserves the destination length, capacity and contents. This policy can
refuse a sparse result that would fit. Keep length and capacity queries
and these algorithms as application interfaces until callers agree on
that tradeoff.

The [decimal fixture](../../crates/memobits-cli/tests/fixtures/portable/decimal.mb)
uses ordinary interfaces for parsing, canonical formatting and checked
addition. It rejects empty and overflowing inputs and preserves the
accumulator on overflow. Construction already supplies an initial value
through `Construct`. Protocol-specific defaults belong to callers.
Key identity and equality alone give no hash distribution guarantee.
Scalar copies into reserved storage are sufficient here. Fallible cloning
of nested owners would need cleanup for partial copies and a decision on
destination rollback. These probes introduce no new Core requirements.

See [Core workloads](core-workloads.md) for application evidence.
