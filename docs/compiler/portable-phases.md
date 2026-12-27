# Portable library and compiler verification

Starting revision `38339389`. The final code run at `7f4325f0` passed
2,830 workspace tests. The one ignored extended fixed-memory case passed
separately. The [guide](../../examples/guide/README.md) passed 415 tests
and returned Ok(42) from source, both Core engines and the Component.

| Area | Working behavior | Boundary |
| --- | --- | --- |
| 1. Storage | [Checked optional slots](../../crates/memobits-core/portable/src/storage.mb) initialize after successful reserve and move owners out once. | Uses existing fallible List allocation. [DenseSlots](../../crates/memobits-core/portable/README.md#untagged-storage) uses an untagged live prefix. Sparse slots retain tags. |
| 2. Collections | [Bounded ring, hash buckets and heap](../../crates/memobits-core/portable/README.md#2-opt-in-collections) support owner-preserving refusal. | Explicit ring growth is linear. [Policy-based hash tables](../../crates/memobits-core/portable/README.md#hash-policies) double before exceeding load one. The embedded Queue still shifts. |
| 3. Loans | [Pair updates](../../crates/memobits-core/portable/README.md#3-checked-pair-access) and [List conflict paths](../../crates/memobits-cli/tests/loan_diagnostics_cli.rs) preserve exclusive access. | No arbitrary dynamic disjointness inference or escaping loans. |
| 4. Generics | [Owned generic record patterns](../../examples/guide/src/generics.mb) match declaration identity. Ranked dispatch works from a source dependency. | Method Self and [generic compound places](../../examples/guide/src/operators.mb) use ordinary conformance and loan checks. |
| 5. Traversal | [Streaming and reusable output](../../crates/memobits-core/portable/src/algorithms.mb) support early termination and reuse. | No general lazy iterator protocol. |
| 6. Tasks | [Agenda](../../crates/memobits-core/portable/src/events.mb) orders, cancels and polls owned tasks. | A host must provide time and wakeups. [Async functions](../language/rules.md#owned-asynchronous-tasks) use explicit polls without stack suspension or parallel execution. |
| 7. Errors | Bounded append checks before transfer. Fallible fold propagates errors. | Infallible allocation can still trap. There is no recovery from arbitrary traps. |
| 8. Text | [Offset conversion](../../crates/memobits-core/portable/src/text.mb) checks UTF-8 and UTF-16 boundaries. | [Optional Unicode 17](../../crates/memobits-core/unicode/README.md) covers grapheme boundaries and four normalization forms. |
| 9. Compiler | [Editor snapshots](../language/lsp.md#revision-lifetime) reuse identical saves and parse tokens in one pass. | No persistent build cache or incremental semantic graph. |
| 10. ABI | [Dense row transport](../language/component-model-contract.md#dense-row-transport) copies compatible layouts in bulk. | No new wire version, stable ABI promise, zero-copy ownership transfer or relaxed depth limits. |

The [application probe](../../benchmarks/portable-collections/README.md)
exercises refusal, recovery and repeated native and browser execution.
The [adapter comparison](../../benchmarks/dense-rows/README.md) isolates
the cost of transferring dense records. The [earlier queue study](queue-measurements.md)
explains why the opt-in ring does not replace the embedded Queue.

## Reproduction

Run from the repository root with a current CLI on PATH. Run Cargo jobs
sequentially. The extended case is intentionally outside the default run.

```sh
mb test --project crates/memobits-core/portable/project.toml
mb test --project examples/guide/project.toml
cargo fmt --all -- --check
cargo test --locked --workspace --no-fail-fast
cargo test --locked -p memobits-cli --test fixed_memory_packages extended_fixed_workloads -- --ignored --test-threads=1
```

The portable package has 27 tests. The cross-engine probe also runs as
`portable_collection_imports_survive_fixed_heap_refusal` in the CLI suite.
Browser verification needs the separate Playwright command in the probe.
