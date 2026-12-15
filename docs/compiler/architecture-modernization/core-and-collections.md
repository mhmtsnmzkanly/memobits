# Core and collections

Plan, operation inventory and next steps for the Core operation set, the
allocation policy (MEM-01) and the List-backed collections. Replaces the former
`CORE_GOAL.md`, `core-inventory.md` and `HANDOFF.md` (2026-12-15). Read the
[execution plan](README.md), [progress ledger](progress.md) and
[verification gates](verification.md) with it. Newer ledger entries supersede
this page. The Core and platform reorganization and the capability-grant model
are proposals; individual slices listed here are implemented and tested.

## Implemented scope

The [operation inventory](#operation-inventory) tracks the first migration. The compiler
uses a typed Rust registry for 34 integer methods, 12 String methods and seven
built-ins. Core emits Wasm instructions during compilation. See the
[extension contract](../../../crates/memobits-core/README.md) for the split
between inline operations and specialized lowering. List storage helpers use the shared
descriptor. Core Lists support a reusable fixed pool under `alloc = false`,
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
without removing it. MEM-01 is only partially verified: see
[next steps](#next-steps) for the remaining acceptance checks. Platform
namespaces remain open.

## Next steps

Collection queue, in order. Steps 1 and 3 shipped on 2026-12-15 (scoped
`KeyMap.read` with read-only primitive projection loans, and destructuring and
transfer of `(record, string)` tuples; see the progress ledger). Only existing
[language rules](../../language/rules.md) and accepted contracts define
language behavior.

| Step | Work and completion evidence |
| --- | --- |
| 2. Mutable access | Scoped exclusive access, for example `update<R>(share self, key: borrow K, writer: borrow fn(share V) -> R) -> R?`. A scratch version works for String values; `V = i32` needs a decision on mutable references to primitive fields and elements (`.share()` of a primitive projection is TE017). Reject overlapping reads, removal, growth or replacement while active. Verify later reuse and early returns. `put` remains the replacement path. |
| 4. General equality | L21 decision required. Define stable reflexive, symmetric and transitive equality. PartialEq alone is insufficient. Test separate equal representations and unequal values. `Self` in interface declarations produces SE002. Keep ID-based compatibility. |
| 5. Hashing | Conditional on step 4 and measured demand. Define equal-key hash consistency, collision handling, load and growth limits. Force collisions, failed growth and deletion. Compare with current linear scans before adopting a table. |
| 6. Iteration | Inventory existing List and array loops. Specify iteration by value or borrow, invalidation and cleanup on break and return. Check duplicate-free visits. Avoid promising order before step 7. |
| 7. Ordering | Decide whether order is observable after replacement, deletion, reinsertion and growth. Preserve Queue FIFO. Document and test any chosen guarantee. |
| 8. Measurement | Compare identical fixtures at the baseline and candidate revisions. Record fixed pages, reuse, allocation refusal, growth under host limits, Wasm bytes/imports, execution engine, input sizes and repeated measurements. |
| 9. MEM-01 acceptance | Check each MEM-01 criterion in the [queue](#queue) against current evidence, including allocation policy, legacy imports, bounded reuse, nested cleanup, binary ownership transfers, source-package settings, external and component paths. Record missing evidence and full verification results. Do not infer closure from the number of tests. |

Tuples whose only heap owners are records, such as `(Note, i32)`, still
report TE017; admitting them needs an IR transport rule change.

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

A program receives host capabilities through explicit grants. Capability
availability is independent of `alloc`: enabling allocation does not grant
console, filesystem, network, entropy, or other host access, and granting a
host capability does not implicitly enable allocation. The exact grant syntax
and host contracts remain subject to the accepted language decisions and
package gates; this document does not establish new source syntax.

Core and platform support should share the same language checks and typed
contracts as user code, with narrowly audited compiler intrinsics where
necessary. Keep one string type: read-only literal and view operations may be
available in Core; owned growth requires allocation. Keep fixed
`array<T, N>` distinct from variable-length collections such as `List<T>`.

## Queue

1. **CORE-01 — Operation-flow inventory.** Map every operation family from
   source spelling and name resolution through type checking, constant
   evaluation, ownership, typed IR, backend emission, and runtime behavior.
   Include Core families, allocation and collection families, and host
   operations for both `std::cli` and `std::web`. Identify duplicated rules,
   current tests, artifacts, imports, and unresolved decisions. Record what is
   shipped today separately from proposed behavior.
2. **CORE-02 — Small primitive pilot.** Based on CORE-01, select a bounded
   primitive operation (initial candidates: `count_ones` and checked `i32 +`)
   and define its semantic contract, implementation seam, and parity tests
   before extraction. Preserve integer widths, overflow behavior, trap sites,
   evaluation order, and the separate user-defined `Add` path. Compare Wasm
   output and diagnostics; do not add generic runtime dispatch to primitive
   operations.
3. **CORE-03 — Staged Core migration.** Migrate only justified operation
   families in small independently verifiable slices: remaining scalar
   operations, strings, arrays, and then allocation-backed collections such as
   `List`, `Box`, `Map`, `Set`, and `Queue`. Each slice records before-state,
   positive and negative tests, parity evidence, Wasm size/import changes, and
   the guide update required for changed or added language behavior. Emit simple
   Wasm instructions inline; add shared helpers only when they have measured
   value and avoid unused helpers, extra host imports, or a separate Core
   binary.
4. **MEM-01 — Allocation and growth policy.** The fixed reusable pool,
   embedded List-backed collections, migration diagnostics and fallible
   collection operations are implemented in bounded slices. Finish verifying
   the contract: precompute bounded storage where provable, preserve rejected
   values, and test capacity guards, reuse, exhaustion and nested cleanup.
   With growth disabled require fixed memory and no memory.grow across source,
   bundled, external and component boundaries. With growth enabled respect
   host limits and test failed growth. Reproduce binary echo of an owned
   string and conflicting source package settings before changing policy.
   The full acceptance contract remains open; see [next steps](#next-steps).
5. **CORE-04 — Remaining common APIs.** Inventory before adding missing math,
   checked numeric operations, conversions, comparisons, UTF-8 and character
   operations, text, slices, ranges, iterators, `Option`, `Result`, memory,
   formatting, hashing, search, sorting, deque, priority queue, string builder,
   and deterministic random operations. Split the work by API family and
   document tradeoffs. Keep host entropy in platform APIs, not Core.
6. **STD-01 — Platform capability APIs.** Inventory and stage `std::cli` and
   `std::web` host operations behind explicit, independently granted
   capabilities. Start with application-backed console and clock needs, then
   consider arguments, entropy, environment, files, paths, and network. Verify
   denied capabilities fail clearly and permitted fixed-buffer console I/O
   remains usable. Gate each service on its host contract and application
   evidence.

## Verification rules

Use the [verification gates](verification.md) and each package's acceptance
criteria. For every supported language feature that changes behavior, update
the runnable guide, expected test count, documented source run, and standalone
Wasm run according to `AGENTS.md`. Keep the guide `main` program small and
returning `Ok(42)`. Record exact tested revision, commands and outcomes,
semantic parity, Wasm size and import deltas, open risks, and the next
unfinished package. Keep deferred decisions explicit. Never infer a release,
merge, or completed migration from this document.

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
`[build] alloc = false`, they use the fixed reusable pool and trap on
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
Each type in the [source package](../../../libraries/collections/README.md) delegates `with_capacity(n)` to `List::with_capacity(n)`.
The resulting collection starts empty with room for at least `n` elements.
For recoverable allocation failure, use `new()` followed by `try_reserve(n)`.

| Type | Representation and lookup | Refusal and ownership |
| --- | --- | --- |
| `IntMap<V>` | List of entries, linear `u32` key comparison | Replace in place. Reserve before constructing a new entry so refusal returns the original value. |
| `KeyMap<K, V>` (source dependency) | Scan `KeyIdentity` IDs; `contains`, `take` and `remove` borrow the query | Keep the original key on replacement. `try_put` returns both incoming owners on refusal; `try_insert_entry` retries that pair. `take` removes and returns the stored pair. `read` lends a stored value to a reader callback without removing it. |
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

#### Public collection design questions (L21, partially addressed)

| Decision | Evidence and proposed acceptance check |
| --- | --- |
| Key equality | Verified collections compare integer keys by value and string keys by exact UTF-8 bytes. `KeyIdentity` opts user types into identity by a stable `u32` projection; this does not provide general `PartialEq` semantics. Any broader equality contract needs a stable equivalence relation and tests with distinct representations of an equal key. Partial equality alone does not establish reflexivity. |
| Hashing | Linear search needs no hash. Before adding a hash table, require equal keys to hash alike and test collisions between unequal keys. |
| Ordering | Queue removal must preserve FIFO. Decide separately whether map and set iteration order survives deletion, reinsertion and growth. |
| Owned lookup | `KeyMap` supports borrowed membership and removal, `take` (removes the entry) and a scoped `read` that lends the value to a reader callback. Scoped mutable access is still open. |
| Failure | `KeyMap.try_put` returns both incoming owners on reserve refusal; `try_insert_entry` can retry the pair. Test that rejected owners remain recoverable and replacements release the incoming duplicate key and old value once. |

L21 remains deferred for general equality, hashing and ordering. Its explicit
`u32` identity-projection slice is implemented in the source package. All
current map and set variants use linear scans.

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

### Collection implementation history (to 2026-12-14)

| Commit | Capability or correction |
| --- | --- |
| 9e9fe58 | Embedded List-backed collections with local declarations and imports taking priority |
| 6b9a469 | Migration diagnostics and separate identities for embedded and imported types |
| 4dc60bb | Exact UTF-8 string keys, duplicate and replacement behavior |
| 8c272cf | Explicit import and repeated replacement coverage |
| 6d6f0e1 | Temporary outcome owner registered once, fixing one TE018 failure |
| 56c819c | Signed integer constructors without breaking inferred text constructors |
| 3c4639f | Public source interface imports, KeyIdentity and KeySet |
| d8c8df4 | KeyMap, owned entry recovery, retry, removal and take |

**Baseline evidence at the last implementation step.** 307 guide tests and
841 selected Rust tests passed. The Rust count combines project, resolve,
analysis and four CLI suites. Workspace check, formatting and Clippy passed.
The guide component returned `Ok(i32(42))`. The full workspace, light configuration and
remote CI were not verified for this tip. Historical full runs do not cover it.

### Source map and invariants

- [Library](../../../libraries/collections/src/api.mb),
  [manifest](../../../libraries/collections/project.toml) and
  [usage examples](../../../libraries/collections/README.md).
  Embedded names are Queue, IntSet, IntMap, Set and Map. Keep legacy List
  and Box imports working. Do not mix embedded and explicitly imported
  versions of the same type at a module boundary.
- Text constructors are `new` and `with_capacity`. Signed constructors are
  `new_i32` and `with_capacity_i32`. Reusing the same concrete constructor
  names caused ME005. Fully generic constructors broke inferred text calls.
  Text compares exact UTF-8 bytes, without normalization. IntSet and IntMap
  use u32. The concrete Map variants currently map string or i32 to i32.
- Import KeyIdentity, KeySet and KeyMap through a source dependency.
  Use both the package import for methods and selected symbols for names.
  [Guide manifest](../../../examples/guide/project.toml),
  [explicit tests](../../../examples/guide/src/collections.mb) and
  [implicit tests](../../../examples/guide/src/core_collections.mb)
  are working examples. Public interface exports are source-only. Check
  [package validation](../../../crates/memobits-project/src/graph.rs)
  and [its tests](../../../crates/memobits-project/src/tests.rs).
- KeyIdentity.key_id returns the complete stable u32 identity. Equal IDs
  designate one record. No secondary equality test or hash table exists.
  KeyMap stores a linear List of pairs. Replacement keeps the original key,
  discards the incoming duplicate key and replaces the previous value.
  Queries borrow the key. `contains` checks membership, `remove` discards the
  pair, and `take` transfers the pair and removes it.
- `try_put` returns None on success and the original pair in Some on refusal.
  `try_insert_entry` accepts the whole option and returns the pending pair
  on refusal or intervening conflict. None is a no-op. Since 2026-12-15 a
  `(record, string)` pair can also be destructured directly.
  The [one-page test](../../../crates/memobits-cli/tests/alloc_layer.rs)
  repeats 4,096 updates, forces refusal, retries and checks the original key.
- The [resolver](../../../crates/memobits-resolve/src/lib.rs) and
  [loader](../../../crates/memobits-resolve/src/loader.rs) embed source.
  Rebuild the CLI after library edits. For ownership changes follow
  [typed IR](../typed-ir.md), [ownership crate](../../../crates/memobits-ownership/README.md)
  and [lowering](../../../crates/memobits-analysis/src/lower.rs).
  Do not weaken validation or register hidden owners twice.

### Work beyond the collection queue

Use the [roadmap](../../roadmap.md), [work packages](work-packages.md),
[feature inventory](../../language/feature-inventory.md) and
[2026-12-15 idea review](../../language/rules.md#15-accepted-not-implemented) together.
Review remaining FW-07/F04 temporary receiver restrictions against current
tests. Numerous temporary projections and transfers already work. Preserve
the findings and known limits instead of reopening all completed slices.

| Area | Next decision and evidence |
| --- | --- |
| CORE-04 common APIs | Inventory each family against source and tests before adding anything. Group numeric math, checked arithmetic, comparisons and conversions first. Then text, UTF-8, characters, slices, ranges, iterators, Option, Result, formatting and memory helpers. Evaluate search, sorting, deque, priority queue, string builder and deterministic random operations separately. Host entropy belongs to the platform. |
| Phase 5 optimization | Deferred by DG-2. Obtain an owner decision based on measured runtime or output size. Start with a pass pipeline and effect model. Then evaluate constants, dead code, inlining, bounds, representation, copies, allocation and tail calls. Preserve trap order and compare optimized and baseline results. |
| Phase 6 library organization | Also deferred by DG-2. Gather duplication evidence before proposing loader, trusted intrinsic, Core and allocation library changes. Reconcile the older layering plan with the newer Core memory policy. Keep compatibility tests and document changes to imports. |
| Phase 7 language and tools | Review individual deferred candidates, ownership and tooling findings. Check the ledger for completed subsets. A candidate needs a decision before a new language rule is introduced. |
| STD-01 and Phase 8 | Proposed CLI and web services need concrete consumers and explicit permissions. Inventory console and clock first, then arguments, entropy, environment, files, paths and network as justified. Test both denied access and allowed fixed-buffer use. Keep browser bridges, binary packages and Component interoperability distinct. |
| Review and delivery | Phases 1–4 and the earlier WP-09 review have local evidence. Repeat the relevant comparisons after substantial changes. Exercise real programs, both Wasm engines, documentation, examples and package boundaries. Record exact revisions and CI outcomes. |

### Focused verification

From the actual review or development checkout, run a focused baseline.
The commands below assume a POSIX shell and the default Cargo target path.
A different guide count is acceptable only when accounted for by later changes.

```sh
cargo build --locked -j2 -p memobits-cli
target/debug/mb test --project examples/guide/project.toml key_map_replaces_values_and_takes_owned_entries
cargo test --locked -j2 -p memobits-cli --test alloc_layer key_map_returns_both_owned_values_when_fixed_pool_growth_is_refused
```

For each supported behavior change add guide assertions, update the expected
count in the [guide README](../../../examples/guide/README.md) and keep
guide main returning Ok(42). Check successful cases and diagnostics.

```sh
target/debug/mb fmt --check --project libraries/collections/project.toml
target/debug/mb fmt --check --project examples/guide/project.toml
target/debug/mb test --project examples/guide/project.toml
target/debug/mb run --project examples/guide/project.toml
target/debug/mb build --project examples/guide/project.toml --output target/handoff.wasm
target/debug/mb run target/handoff.wasm
target/debug/mb exec target/handoff.wasm
target/debug/mb build --component --project examples/guide/project.toml --output target/handoff-component.wasm
target/debug/mb exec target/handoff-component.wasm
cargo test --locked -j2 -p memobits-project -p memobits-resolve -p memobits-analysis
cargo test --locked -j2 -p memobits-cli --test cli --test alloc_layer --test fixed_memory_packages --test fw03_followups
```

For closure use the full [verification contract](verification.md), including
workspace tests, the documented example corpus, formatting, Clippy and both
smoke configurations. Run default and light builds sequentially in a shared
target directory. Restore the default CLI afterwards. Local results do not
establish remote CI success.

For every slice append a dated ledger entry with scope, tests, failures,
unverified paths, compatibility impact, artifact differences and the next
action. Update the relevant library and language docs. Review the diff,
check links and commands and commit only the intended files. Report the
revision, counts and any open risks.
Never include scratch probes, private notes or build artifacts in a source
commit.

### Pilot baseline

Track F04, numeric inference and ownership regressions against real apps.
At 65ca865, use a temporary copy of examples/guide/project.toml with only
src/main.mb. Build with mb build --project and run the standalone Wasm.

- `fn main() -> u32 { let n := 7u32; n.count_ones() }` produced 82 bytes and i32(3).
- `fn add(x: i32, y: i32) -> i32 { x + y } fn main() -> i32 { add(40, 2) }`
  produced 426 bytes and i32(42).
