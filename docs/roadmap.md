# Memobits roadmap and status

Status updated: 2026-12-16. This page answers three questions: what is
happening now, what comes next, and what is deliberately later. Binding
language rules live in [language/rules.md](language/rules.md); the
feature catalog is [language/feature-inventory.md](language/feature-inventory.md).
Research items need a decision before scheduling.

Memobits compiles programs to WebAssembly. `mb run` and `mb test` use Wasmi;
`mb exec` uses Wasmtime. Components, local source and binary package graphs,
private package metadata and a bounded CLI console profile are experimental
interfaces, not stable cross-language ABIs (see the
[Component contract](language/component-model-contract.md) and the
[package dependency contract](language/package-dependencies.md)).

## Now

The [architecture review](compiler/architecture-modernization/final-report.md)
covers the changes through D5. [E1](compiler/architecture-modernization/progress.md#e15-collection-costs)
covers temporary List reads, record tuples, ownership analysis, memory
stability and collection costs. [E2](compiler/architecture-modernization/progress.md#e2-compiler-library)
shares compiler phases between the CLI and editor. [E3.1](compiler/architecture-modernization/progress.md#e31-ir-verification)
checks IR boundaries. [E3.2](compiler/architecture-modernization/progress.md#e32-syntax-snapshots-and-edit-experiments)
measures syntax snapshots. [E3.3](compiler/architecture-modernization/progress.md#e33-transitive-effects)
tests transitive effects. [E4](compiler/architecture-modernization/progress.md#e4-optimizer-decision)
keeps DG-2 closed. [E5.1 and E5.2](compiler/architecture-modernization/progress.md#e51-queue-and-e52-hash-indexes)
retain current collections. [E5.3–6](compiler/architecture-modernization/progress.md#e53-through-e56-core-experiments)
cover text construction, iteration, math and binary framing.
The [progress ledger](compiler/architecture-modernization/progress.md)
records completed work, local verification and the remaining stress-test
findings. The [Core and collections plan](compiler/architecture-modernization/core-and-collections.md#next-steps)
maps MEM-01 acceptance criteria to regression tests. The [modernization plan](compiler/architecture-modernization/README.md)
keeps Phases 5 and 6 behind decision gate DG-2.

Check the [feature inventory](language/feature-inventory.md) before picking
a task. Direct calls with named arguments and parameter defaults (LANG-17),
optional member access (LANG-18), public symbol re-exports (PKG-02) and
editor document formatting (TOOL-03) have executable coverage. Check the
recorded boundaries before proposing an extension.

## Work list

A covered compiler correctness before the B language changes and C editor
work. D follows measured need and the modernization gates.
For each [accepted language change](language/rules.md#15-accepted-not-implemented),
pin down syntax, evaluation order, ownership, diagnostics and failure cases.
Add executable guide coverage before marking it shipped.

### A. Compiler fixes and verification (do first)

1. Completed [A1](compiler/architecture-modernization/progress.md#a1-owner-transfers).
   Block tails can move local owners, structs can own fixed arrays of Lists,
   and functions returning a List can end in `[]`.
2. Completed [A2](compiler/architecture-modernization/progress.md#a2-diagnostic-recovery).
   F38 follows resolver symbols and selected calls. Unrelated uses of the
   same name no longer hide ownership errors.
3. Completed the [A3 receiver review](compiler/architecture-modernization/progress.md#a3-temporary-receiver-review).
   The [remaining limits](language/known-limits.md#temporary-owners-f04)
   include escaping loans and writes to temporary places.
4. Implemented [A4 internal tuple transport](compiler/architecture-modernization/core-and-collections.md#record-only-tuple-transport)
   for record keys paired with scalar values. External ABI restrictions remain.

### B. Language work

1. Implemented [B1 float shorthand](../examples/guide/src/numbers.mb). `1.5f` denotes `1.5f32`.
2. Implemented [B2 grouped bindings](../examples/guide/src/ownership.mb) for `let` and `var` (L04).
3. Implemented [B3 multiple assignment](../examples/guide/src/ownership.mb) to disjoint places (L05).
4. Implemented [B4 labelled loops](../examples/guide/src/numbers.mb) and targeted `break`/`continue` (L08).
5. Implemented [B5 increment and decrement statements](../examples/guide/src/numbers.mb).
6. Implemented [stepped and reversed loops and range values](../examples/guide/src/numbers.mb) (B6a and B6b, L09).
7. Implemented [B7 contextual nominal enum unit variants](../examples/guide/src/enums_outcomes.mb). Payload variants remain later work.
8. Implemented [B8 bodyless type construction](../examples/guide/src/aggregates.mb) with `Token()` (TYPE-04).
9. Implemented [B9 per-instance struct field defaults](../examples/guide/src/aggregates.mb) (IDEA-05).
10. Implemented [B10 optional coalescing](../examples/guide/src/enums_outcomes.mb) with lazy fallback evaluation (L14).
11. Implemented [B11 interpolation expressions](../examples/guide/src/text.mb) with formatting (L19).
12. Implemented [B12 contextual record literals](../examples/guide/src/aggregates.mb) using nonempty field lists (TYPE-06).
13. Implemented the [collection steps](compiler/architecture-modernization/core-and-collections.md#next-steps)
    (L21, L22). Scoped mutation, general equality and ordered visits
    are implemented. Rust Core implements both custom key families.
    Hashing remains conditional on measured demand.
    See [measurements and MEM-01 verification](compiler/architecture-modernization/core-and-collections.md#mem-01-acceptance-review).
14. Implemented [List spread and comprehensions](../examples/guide/src/collections.mb)
    in an expected List position (L17, L18).
15. Implemented [checked byte views and endian cursors](../crates/memobits-core/byte-io.md)
    in Rust Core for fixed byte arrays (L23). General collection slices remain unscheduled.
16. Implemented per-host [manifests](language/package-dependencies.md),
    [postcard headers and JSON locators](language/artifact-header.md),
    startup grants and the [standalone runner](../crates/memobits-cli/README.md).
    Source packages can export interfaces. The CLI console serves the
    [text I/O app](../examples/apps/text-io/README.md) and
    [optional report](../examples/topics/optional-console/README.md).
    Further services require an application under
    [WP-08a](compiler/architecture-modernization/work-packages.md#wp-08a--application-driven-host-capabilities).

### C. Tooling

1. Implemented [LSP workspace consistency, references, rename and semantic
   tokens](language/lsp.md) with formatting preserved (L26, WP-07c).

### D. Architecture and optimization

1. Reused [typed dispatch in analysis](compiler/architecture-modernization/progress.md#d1-typed-dispatch)
   for selected methods, outcomes, host results and operators.
2. Completed the [common Core API inventory](compiler/architecture-modernization/core-api-inventory.md) (CORE-04).
3. [Deferred](compiler/architecture-modernization/progress.md#d3-optimization-gate) until DG-2 approval and measured demand. Follow the [Phase 5 packages](compiler/architecture-modernization/work-packages.md#phase-5--verified-optimization-engine)
   for the pass pipeline and effect model, constant folding, dead code,
   inlining, bounds checks, copy and allocation elimination and tail calls.
   Preserve trap order and compare with the baseline measurements.
4. [Deferred](compiler/architecture-modernization/progress.md#d4-physical-library-gate). Physical Core and allocation library sources and trusted intrinsic
   declarations (Phase 6) require DG-2, evidence of need and WP-05c
   inlining from Phase 5 before WP-06a can start.
5. Completed the [WP-09 review](compiler/architecture-modernization/final-report.md) of the final code revision.

### E. Compiler maturity and architecture

The [five-track plan](compiler/architecture-modernization/roadmap-e.md)
has completed its first review cycle. E1 addressed ownership and measured
memory and collections. E2 extracted the compiler library. E3 added IR
checks and isolated syntax and effect experiments. E4 requires evidence
and DG-2 approval. E5 retained existing Core APIs after workload checks.

The next recommended measurement is an editor edit replay on an idle
runner. Separate queueing from parsing and semantic work, compare p95
with the E2 baseline and check cancellation before enabling any cache.

## Research list

These topics need a decision before scheduling. The
[compiler architecture study](compiler/architecture-modernization/compiler-options.md)
compares isolated loan replay prototypes and outlines experiments for a
compiler library, editor diagnostics, lossless syntax and IR validation.
It includes [reproducible measurements](compiler/architecture-modernization/compiler-probes.md).
Production changes remain separate from this research.

| Topic | Question |
| --- | --- |
| Function-local `static` (from IDEA-04) | What are the costs: initialization order, storage duration, reentrancy, test isolation, Wasm globals versus memory? Adopt if the disadvantages are small. |
| `readonly` struct fields (from IDEA-05) | What does it add over private fields with accessor functions? |
| `on_panic` host hook (IDEA-11) | Is there a real use case? A trapped instance must never resume. |
| Allocation policies per module or scope (M02) | Precedence and inheritance; a nested scope must not loosen `allocator = "fixed"`. |
| Transitive effect model (M03) | Conservative effect summaries over the call graph (allocation, release, host calls, traps), including generics, closures, indirect and imported calls. Prerequisite for M02 and useful for the optimizer. |

## On hold

- JSON, a browser/JavaScript host, richer file, network and time APIs, remote
  package distribution (L25). These need concrete consumers and security
  contracts.
- Tasks and parallel execution (IDEA-10): too early.

## Decisions and verification that apply across slices

- Keep unresolved representations gated. Fixed-length arrays, recursive values,
  functions, and borrowed/shared references need explicit external contracts;
  WIT resources are not automatically equivalent to Memobits ownership or loans.
- Preserve existing behavior when extending an ABI. Compare source, core Wasm,
  and Component execution where all three apply, including failure and cleanup
  paths. Engine parity applies to the supported artifact scope, not every possible
  WebAssembly proposal.
- When changing a supported language feature, update and run the executable guide
  in `examples/guide/` as required by [AGENTS.md](../AGENTS.md). Record actual
  test results rather than treating an older count as current evidence.
- Keep the existing bounded console integration distinct from additional WIT host
  capabilities. Broader WASI support is not implied by that integration.
