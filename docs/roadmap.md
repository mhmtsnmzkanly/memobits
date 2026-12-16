# Memobits roadmap

The first A–E cycle is complete. The [feature inventory](language/feature-inventory.md)
links shipped behavior to tests. The [progress ledger](compiler/architecture-modernization/progress.md)
records the evidence and remaining stress findings.

## Work list

1. **Recommended measurement.** Replay the same editor edits on an idle runner.
   [E2](compiler/architecture-modernization/progress.md#e2-compiler-library)
   improved median latency but p95 rose from 101.81 to 107.49 ms on a shared
   host. Measure queue time, parsing and semantic checks separately. Verify
   cancellation and stale results before considering a production cache.
2. **Accepted language work.** Contextual payload variants remain open under
   [section 15](language/rules.md#15-accepted-not-implemented). Start with
   [contextual unit variants](../examples/guide/src/enums_outcomes.mb).
   Specify inference, evaluation order, ownership and ambiguous cases before
   implementation. Cover both valid programs and diagnostics.
3. **Conditional work.** Revisit [collection indexing](compiler/architecture-modernization/core-and-collections.md#next-steps)
   or new Core APIs when an application demonstrates a need. Additional host
   services follow [WP-08a](compiler/architecture-modernization/work-packages.md#wp-08a--application-driven-host-capabilities).

## Completed work and gates

| Track | Outcome |
| --- | --- |
| A · Correctness | [TE018 repairs](compiler/architecture-modernization/progress.md#a1-owner-transfers), diagnostic recovery, [temporary receiver limits](language/known-limits.md#temporary-owners-f04) and [record tuple transport](compiler/architecture-modernization/core-and-collections.md#record-only-tuple-transport). |
| B · Language and Core | [Guide](../examples/guide/README.md), [Core collections](../crates/memobits-core/collections.md), [byte cursors](../crates/memobits-core/byte-io.md), [package exports](language/package-dependencies.md) and [startup permissions](language/artifact-header.md). |
| C · Editor | [Workspace navigation, rename, semantic tokens and formatting](language/lsp.md). |
| D · Architecture | [Typed dispatch](compiler/architecture-modernization/progress.md#d1-typed-dispatch), [Core inventory](compiler/architecture-modernization/core-api-inventory.md) and [WP-09 review](compiler/architecture-modernization/final-report.md). |
| E · Compiler maturity | [E1–E5](compiler/architecture-modernization/roadmap-e.md) covered memory, compiler extraction, IR verification, syntax and effect experiments, and Core workloads. |

[DG-2 remains closed](compiler/architecture-modernization/progress.md#e4-optimizer-decision).
Production optimization needs a measured problem and owner approval.
Physical library sources also depend on WP-05c inlining. The
[work packages](compiler/architecture-modernization/work-packages.md)
define the acceptance criteria.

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
| Transitive effect model (M03) | The [E3.3 experiment](compiler/architecture-modernization/progress.md#e33-transitive-effects) is test-only. What evidence would justify production use for M02 or optimization? |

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
