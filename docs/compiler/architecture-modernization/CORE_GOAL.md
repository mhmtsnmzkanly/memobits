# Core and platform implementation goal

This document records the proposed architecture and work queue; the full
architecture proposal is not shipped. Verified implementation slices are
listed below and in the [handoff](HANDOFF.md). Start from the
[execution plan](README.md), [progress ledger](progress.md), accepted language
decisions, feature inventory, and package-specific verification gates.
Preserve unrelated work and existing language behavior unless a separately
approved feature package changes it.

## Implemented scope

The [inventory](core-inventory.md) tracks the first migration. The compiler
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
removes an entry; a safe non-removing read remains the next collection task.
MEM-01 is only partially verified: consult the
[2026-12-14 handoff](HANDOFF.md) for tested scope and remaining acceptance
checks. Platform namespaces remain open.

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
4. **MEM-01 — Allocation and growth policy.** Precompute bounded storage
   where provable and use a configurable reusable pool for other requests.
   Move List, Box, Map, Set and Queue to Core with migration diagnostics for
   old alloc imports. Implement with_capacity and fallible insertion preserving
   rejected values. Document the change from today's no-allocator guarantee.
   Test 100 pushes with a capacity guard, reuse, exhaustion and nested cleanup.
   With growth disabled require fixed memory and no memory.grow across source,
   bundled, external and component boundaries. With growth enabled respect
   host limits and test failed growth. Reproduce binary echo of an owned
   string and conflicting source package settings before changing policy.
   This acceptance contract remains open: the fixed pool and listed Core/source
   collection slices are implemented, with remaining evidence tracked in the
   [handoff](HANDOFF.md).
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

## Verification and handoff

Use the [verification gates](verification.md) and each package's acceptance
criteria. For every supported language feature that changes behavior, update
the runnable guide, expected test count, documented source run, and standalone
Wasm run according to `AGENTS.md`. Keep the guide `main` program small and
returning `Ok(42)`. Record exact tested revision, commands and outcomes,
semantic parity, Wasm size and import deltas, open risks, and the next
unfinished package. Keep deferred decisions explicit. Never infer a release,
merge, or completed migration from this document.

## Status: architecture proposed; implementation slices verified

The Core and platform reorganization and capability-grant model remain
proposals. Individual slices such as fixed-pool allocation and source-backed
collections are implemented and tested, but they do not establish completion
of the broader MEM-01 acceptance contract or the proposed `std::cli` / `std::web`
organization. See the [current handoff](HANDOFF.md) and
[progress ledger](progress.md) for the verified state and open work.


## Pilot baseline

Use a gpt-6-luna subagent for bounded implementation and review its diffs.
Track F04, numeric inference and ownership regressions against real apps.
At 65ca865, use a temporary copy of examples/guide/project.toml with only
src/main.mb. Build with mb build --project and run the standalone Wasm.

- `fn main() -> u32 { let n := 7u32; n.count_ones() }` produced 82 bytes and i32(3).
- `fn add(x: i32, y: i32) -> i32 { x + y } fn main() -> i32 { add(40, 2) }`
  produced 426 bytes and i32(42).
