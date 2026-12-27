# Compiler and host refactor results

Phases 0 through 8 are complete. The [verification contract](../verification.md)
sets the acceptance criteria for subsequent changes. Historical source links
point to the audited revision so their line numbers remain reproducible.

Phases 0 and 1 cover measurement and independent review of `fb71d178`.
[Phase 2 results](phase-2.md) cover the first two experiments on top of
`a287c3ec`. The runner reuses validated binary input. Each invocation
needs fresh Wasmi translation state to preserve fuel accounting. [Phase 3](phase-3.md) covers
native transfer and allocation costs. [Phase 4](phase-4.md) covers semantic
analysis and lowering. [Phase 5](phase-5.md) covers package transfer cleanup
and outcome enum classification. [Phase 5.1](phase-5-1.md) covers invalid
allocator replies and pre-entry rollback. [Phase 6](phase-6.md) covers
browser payload allocation and Worker transfer. [Phase 7](phase-7.md) covers
editor revisions, validated IR and conditional function erasure. [Phase 8](phase-8.md)
covers List append, Queue and map measurements, Wasm encoding and optional
passes. The [RGB Studio follow-up](rgb-performance.md) measures bounded
dispatch, checked arithmetic, List operations and browser transfers.

## Evidence

| Review | What it measures or inspects |
| --- | --- |
| [Baseline](baseline.md) | Clean and incremental builds, 24 compiler and stage measurements, 35 compiler configurations, suite timing |
| [Semantic analysis](semantics.md) | Resolution, type environments, generic specialization, lowering, ownership, IR and editor latency |
| [Guest execution](guest.md) | Core collections, allocator calls, Wasm code size, fuel, retained pages, both engines and Component adapters |
| [Platform](hosts.md) | Native and browser sessions, Worker delivery, streaming, copies, grants and cleanup |
| [Architecture](architecture.md) | Package graph, overlap, slow test paths, independent review and corrections |

The original measurements prioritized the **loan checker**. At 100
moved-string blocks, type-only analysis took 4.31 ms and full project
ownership analysis took 158.67 ms at the median. At 100 independent
scalar helpers, those paths were 3.91 and 4.63 ms. The generated cases
have different instruction counts and control flow. Use the same shape
before and after each change. Neither a large file nor a repeated pattern
alone demonstrates a hot path.

## Completed experiments

Each row is a separate experiment. The first two ran independently
with a single measurement queue. Start with counters and a reversible
prototype. Assign priority by measured cost, correctness exposure and the
number of clients affected. Risk refers to changing existing semantics.

| Experiment | Risk | Implemented scope | Decision and rollback criteria |
| --- | --- | --- | --- |
| 1 | High | Ownership. Implemented block-local liveness boundaries, adjacent active-loan reuse and monotone provenance joins. Packed bits remain a separate experiment. | Compare 10, 30 and 100 moved-string blocks, simple helpers and guide tests. Require lower peak memory or time with identical move/loan diagnostics. Stop on any alias, drop, control-flow or diagnostic divergence. |
| 2 | Medium | Test runner. Implemented one root validation per test command. Create a fresh engine, module, store and instance for every selected export. | Compare one artifact with zero, one, thirteen and all tests. Check traps, fuel reset, initialization, grants, memory, ordering and filters. Reject state leakage or a material small-selection regression. |
| 3 | Low to medium | Native wire. Implemented checked fixed arities, typed integer callbacks and one length read per CSV chunk. Packed reads remain available for binary fields. | Compare bytes per second, allocation requests and call counts in both engines. Test 0–3 byte tails, split records, malformed input, fixed budgets and denied capabilities. Preserve the scalar ABI. |
| 4 | Medium | Semantic data. Implemented borrowed module facts, local identity indexes, shared environments and a separately measured type instance index. | Verify the same IDs, order, specialization bounds, shadowing, default results and diagnostics in type-only, full and editor paths. No syntax addresses may survive their snapshot. |
| 5 | High | Runtime and packaging. Shared the release order for package transfers, retaining engine handles and memory access in adapters. Added a shared enum classifier and Core and Component acceptance matrix. | Exercise nested owners, borrowed results, refusal, invalid descriptors, early return, partial transfer and post-return cleanup. Require identical bytes for pure extraction. Keep separate predicates for intentional ABI differences. |
| 6 | Medium | Browser. Implemented lazy turn storage, a single broker snapshot and transfer of exact private binary buffers. | Compare page and Worker separately. Check sender detachment, cancellation, closed sessions, queue overflow, memory growth, stale handles and ID reuse. Never transfer guest memory or retained caller storage. |
| 7 | High | Editor and compiler. Implemented immutable document revisions, fresh project checks, borrowed structural validation and a no-erasure fast path. | Compare edits, bursts, recovery, cancellation and multiple roots against fresh checks. Invalidate on source, dependency, resource, feature or target changes. Retain validation at public boundaries and after transformations. |
| 8 | High | Core storage and codegen. Optimized append with spare capacity and Wasm encoding. Measured queues, maps, collisions, owners, fragmentation and optional passes. Retained storage layouts and pass defaults. | Require FIFO, stable order, rollback, fixed-page fit, live-block cleanup and actual speed or size benefit. Keep current storage and flags until these gates pass. |

## Architectural limits

* Keep syntax, semantic decisions, lowering and verification distinct. Extract
  a focused operation when its evidence and contracts are clear. Avoid a
  rewrite that combines independent type checking and lowering changes.
* Keep the portable Core free of host dependencies. Compare a shared table
  of wire signatures, opcodes, status codes, grants, ownership transitions
  and limits with both implementations before proposing code generation.
  Preserve supported differences such as native SQLite and browser IndexedDB.
* A new host needs explicit capabilities, ownership, cleanup, budgets and
  conformance tests. No generic JavaScript escape hatch, unbounded guest
  view, blocking browser import or cross-tenant instance cache is needed.
* Separate compile-time cost, engine preparation, repeated execution, and
  end-to-end application time. The results do not establish a universally
  faster engine. Treat heap requests, live allocations, reserved pages and
  process RSS as separate quantities.

## Acceptance for future changes

1. Record the candidate commit, baseline, toolchain, workloads, flags and
   memory/fuel settings. Alternate matched runs in a quiet environment.
   Retain raw samples, median and spread. Use at least three warmups and
   ten trials for stable timings. Repeat single setup and suite observations
   before treating differences as actionable.
2. Run the [equivalence procedure](../verification.md#behavioral-equivalence)
   on both revisions. Compare status, diagnostics including spans and order,
   WIT, exports, traps, refusal, locks, hashes and output. Check identical
   Wasm for pure refactors. Explain and validate intentional codegen changes.
3. Run [generated comparisons](../differential-generation.md), negative
   ownership cases, boundary sizes and repeated calls with cleanup checks.
   Include fixed and growable memory and the separately ignored workload.
   Use independent oracles because both engines consume the same compiler output.
4. Run workspace, feature-reduced CLI/runner, guide, example and Component
   checks. Run [platform parity](../../../crates/memobits-runner/platform/README.md)
   with the same artifact on both engines, Chromium page and Worker, and
   the [browser suites](../../../crates/memobits-runner/web/platform/README.md).
5. Apply the [measurement contract](../verification.md#benchmarks-and-quantitative-gates).
   Investigate repeatable median regressions above 5% and review smaller
   changes against noise. Accept performance work only for demonstrated
   gains in a named metric. Reject any unauthorized behavior or safety
   change regardless of speed. Keep each change independently reversible.
