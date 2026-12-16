# Roadmap E — Compiler maturity and architecture

Planning baseline **b5cc3c3**, 2026-12-16. The [ledger](progress.md) records
E1–E3 implementation and experiments, the closed E4 gate and the E5
consumer decisions. The following acceptance criteria describe the plan. The [language rules](../../language/rules.md),
[feature inventory](../../language/feature-inventory.md) and
[modernization gates](README.md#4-sequence-and-gates) remain authoritative.
Record decisions and measured results in the [progress ledger](progress.md).

| Track | Start condition | Deliverable |
| --- | --- | --- |
| E1. Correctness and performance | Current main and the A3 review | Regression corpus and reproducible compiler and collection baselines |
| E2. Compiler library | E1 diagnostics and timing baselines | CLI and editor share one compilation API |
| E3. IR and syntax | E2 phase boundaries and editor fixtures | Verified IR and measured editor prototypes |
| E4. Optimization | Measured need, DG-2 approval and verified IR | Independently tested passes with a reference mode |
| E5. Rust Core | E1 collection measurements and a consumer for each extension | Compatible collection improvements and individual API decisions |

Work through E1, E2 and E3 in order. Review E4 next. If its gate stays
closed, continue with eligible E5 work. E5 can use the existing Rust Core
independently of the optimizer. Physical library layering still follows
Phase 6 and its separate prerequisites.

## E1. Correctness and performance

1. **E1.1 — Temporary receivers (F04).** Reproduce the [remaining cases](../../language/known-limits.md#temporary-owners-f04)
   in the [List suite](../../../crates/memobits-cli/tests/cli_cases/lists.rs).
   Compare direct, block-wrapped and indirect calls returning a primitive
   List followed by `get(0)`. Test discarding a fresh List at a block tail
   separately (TE018). Trace each difference through analysis, ownership
   and lowering. For each confirmed bug, retain a failing-first regression
   and verify single evaluation, cleanup on early exit and source/Wasm
   agreement. Keep negative tests for escaping loans, writes to temporaries
   and moves out of named owners. Record any required rule decision before
   extending accepted programs.
2. **E1.2 — Record tuple transport (A4).** Follow the [A4 design](core-and-collections.md#record-only-tuple-transport).
   First align type admission and IR validation, then implement internal
   calls, returns and destructuring. Exercise `KeyMap.take` with a record
   key and an i32 value, repeated and nested owners, discarded fields and
   rejected siblings. Verify exactly one release per live owner under a
   fixed pool. Preserve external ABI restrictions.
3. **E1.3 — Ownership cost.** Repeat the [loan replay experiments](compiler-options.md)
   on current main. Measure state reuse and sharing a structurally checked
   IR separately. Require identical ordered diagnostics and spans on valid,
   invalid and malformed inputs. Retain independent ownership validation.
   The historical 187.3 to 156.5 ms result covers one mini-games subroutine.
   Report total compile time and peak memory separately before adoption.
4. **E1.4 — Memory stability (FW-07).** Reconcile open findings against the
   [memory suite](../../../crates/memobits-cli/tests/fw07_memory_stability.rs).
   Reuse one instance across repeated success, failure and early-return
   paths. Track live allocations and memory pages after warmup under fixed
   and growable limits. Distinguish retained capacity from leaked owners.
   Give every reproducible leak a minimized regression and rerun it after
   repair. List unresolved cases individually.
5. **E1.5 — Collection costs.** Extend the [collection measurements](core-and-collections.md#next-steps)
   with FIFO churn, lookup hits and misses, removal and reinsertion at
   increasing sizes. Compare Wasmi and Wasmtime separately. Record time,
   peak pages, allocation failures and artifact size. Identify the workload
   and break-even size that would justify each E5 experiment.

## E2. Compiler library

1. Inventory the CLI and LSP paths from source loading through diagnostics.
   Capture clean, incomplete, multi-package and unsaved-buffer fixtures.
   Count semantic checks per revision and record editor median and p95
   latency. Trial reuse of typed facts before moving orchestration.
2. Introduce an internal `memobits-compiler` crate with a check request
   carrying source snapshots, project settings and target configuration.
   Return file identities, diagnostics and typed results. Keep filesystem
   policy, console output, editor transport and execution in the callers.
   Add artifact emission as a separate operation.
3. Migrate CLI checking first, then LSP overlays, then CLI builds. Remove
   duplicate orchestration once both consumers pass. Verify an in-memory
   client can check without Wasmi or Wasmtime in its dependency graph.
   Compare diagnostics, source ranges, exit codes, Wasm bytes and package
   metadata against the captured fixtures. Reject stale editor results and
   verify one semantic check per clean revision.

## E3. IR and syntax

- **IR verification.** Map existing [typed IR](../typed-ir.md) checks to
  E2 boundaries. Validate types, control flow, ownership, cleanup and spans
  after lowering and each transformation in verification builds. Inject
  malformed IR and require deterministic rejection before code generation.
- **Lossless syntax.** Prototype token retention and parser events for
  grouped imports and malformed declarations. Reconstruct comments, CRLF,
  Unicode and interpolation byte for byte. Compare AST meaning, formatter
  idempotence, recovery diagnostics and rename ranges with the current parser.
- **Incremental parsing.** If parsing dominates edit latency, reparse the
  enclosing item with full-file fallback on lexical or delimiter changes.
  Replay edits and compare each result with a fresh parse.
- **Incremental compilation.** Cache immutable syntax snapshots first.
  Add semantic reuse only after tracking imports, exports, generic evidence,
  Core revision, target and host settings. Test edits, deletion, cancellation
  and configuration changes against cold builds. Bound memory per workspace.
  Publish p50, p95 and peak memory before retaining either cache.
- **Effects.** Draft conservative summaries for moves, loans, drops,
  reads, writes, allocation, host calls, traps and divergence. Test recursive
  calls and unknown targets on paper and in isolated fixtures. Keep the M03
  transitive effect proposal separate from the gated WP-05a implementation.

## E4. Optimization

Record the WP-01c bottleneck and explicit owner decision at DG-2 before
production work. Follow the [Phase 5 dependencies](work-packages.md)
and compare each change with optimization disabled.

| Package | Scope | Required evidence |
| --- | --- | --- |
| WP-05a | Deterministic pass pipeline and effect model | Identity parity, invalid IR rejection and stable source mapping |
| WP-05b | Constant folding, propagation and dead code elimination | Preserve overflow, NaN, signed zero, lazy branches, effects and trap order |
| WP-05c | Inline small direct scalar calls | Single argument evaluation, recursion limits and code size budget |
| WP-05d | Remove proven redundant bounds checks and study aggregates | Range and alias proofs, boundary and out-of-range regressions |
| WP-05e | Evaluate copy elimination, allocation reuse and tail calls separately | Preserve allocation failure, cleanup, stack, fuel and ABI contracts |

Compare outputs, diagnostics, traps, artifact size, fuel and elapsed time
on the same workloads. Defer any pass without a demonstrated benefit or
with an unresolved observable difference.

## E5. Rust Core

Use the [Rust Core catalog](../../../crates/memobits-core/src/library/mod.rs)
and existing compiler checks. Keep shipped APIs and ordering guarantees.
Evaluate each candidate independently against a real program.

| Candidate | Experiment and acceptance criteria |
| --- | --- |
| Ring-buffer Queue | Compare against shifting on dequeue. Test wraparound, growth failure, FIFO order and release of owned elements. |
| Hash-backed Map and Set | Require an application bottleneck first. Specify equal-key hash consistency and test forced collisions, deletion, failed growth and stable iteration against linear scans. |
| StringBuilder | Compare repeated concatenation with buffered construction. Verify Unicode, empty input, capacity failure and ownership on finish. |
| Iterators | Identify a use case beyond scoped visits. Specify invalidation and loans, then test early exit, mutation conflicts and cleanup. |
| Math functions | Inventory missing operations in applications. Define precision and domain behavior and compare boundary values across engines. |
| Byte and binary serialization | Build on fixed-buffer cursors. Specify byte order, lengths and failure behavior. Test round trips, truncation, invalid lengths and cursor position after failure. Keep package metadata and ABI formats separate. |

For each public extension, record the consumer, proposed API, ownership
contract and decision before implementation. Keep the existing implementation
when the experiment shows no useful gain.

## Delivery and verification

- Make each numbered step or experiment independently reviewable. Split
  investigations, behavior changes and optimizations into separate commits.
  Record deferred decisions with the evidence needed to reopen them.
- Follow the [verification contract](verification.md). Use the same toolchain,
  inputs and host for paired measurements. Start with two build jobs, two
  test threads and one benchmark at a time on the shared runner. Record
  warmups, sample counts, medians, tails and memory alongside exact revisions.
- Update affected contracts, examples and the [guide](../../../examples/guide/README.md)
  for supported behavior changes. Check links, record tests and remaining
  risks in the ledger, then run `cargo clean` and remove experiment outputs
  before committing. Verify Full CI on the exact implementation revision.
