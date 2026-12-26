# Portable language and compiler round

This index records the round beginning at `738b9f32`. The linked reports contain
the methods, evidence and limits for each package.

| Package | Findings and validation | Open work |
| --- | --- | --- |
| A · Allocation | [Dense storage research](dense-storage-research.md) covers private ring ownership, failure and reuse tests, plus bounded direct-call capacity estimation. | The ring remains experimental. Replacing Queue or introducing compiler-owned dense descriptors needs a design decision and production safety and performance gates. Automatic sizing remains a heuristic and excludes loop-driven Segments requests. |
| B · Language consistency | [Language consistency review](language-consistency-review.md) records baseline and candidate probes. Borrowed nested Box matches now lower without panicking. Ownership regressions and the runnable guide cover the fix. | Reference-valued block results and owned matches through multiple Box levels retain their existing restrictions. Changing the language contract requires owner approval. |
| C · Numeric safety | [Numeric verification](numeric-verification.md) covers independent integer boundaries, casts and traps. The constant evaluator now rounds directly to f32. | The matrix samples boundaries and does not enumerate all operands. |
| D · Portable Core | [Portable Core research](portable-core-research.md) compares traversal and storage contracts, bounded keys and HTTP byte search. The HTTP parser retained its original loop after the trial showed slower runtime and larger artifacts. | General borrowed slices and iterator adapters need a lifetime and workload decision. General hash storage and public bounded-key collections remain unshipped. |
| E · Robustness and hosts | [Differential generation](differential-generation.md) covers parser mutations, ownership, IR and Core execution. [Portable round](portable-round.md) records workload and host checks with artifact identity and capability limits. | The corpus is bounded. Production game, browser and Worker adapters need explicit resource and capability contracts. |
| F · Measurement and delivery | [Portable round](portable-round.md) describes timing, artifact size, linear pages and reservation instrumentation, including measurement limitations. | Reservation counts do not establish copied bytes or live allocation size. Compare measurements under the documented conditions. |

The round keeps the existing language rules and public storage contracts.
Proposals affecting those contracts require owner decisions before shipment.
See the [prior deferrals](../roadmap.md#on-hold) and
[compiler decision gates](../roadmap.md#compiler-decision-gates) for earlier
constraints. Use the [verification contract](verification.md) to check the
current checkout and the [roadmap](../roadmap.md#work-list) for work order.
