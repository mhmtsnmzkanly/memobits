# Portable library and compiler verification

The async and incremental work from `507c051e` passed 2,846 workspace tests and the
separate extended fixed-memory test. The [guide](../../examples/guide/README.md)
passed 424 tests and returned Ok(42) from source, both Core engines and
the Component. The [timer session](../../benchmarks/async-session/README.md)
returned 42 in Chromium on both the page and a Worker with 18 total pages
and one fixed heap page. The [Unicode client](../../benchmarks/unicode-client/src/main.mb)
returned Ok(42) across the four native paths. The browser probe repeated
it 4,096 times per context on 22 total pages with no growth.

The [typed task tree](../../benchmarks/task-tree/src/main.mb) completed
one parent and cancelled another in each of 256 rounds per call. The
[sparse storage probe](../../benchmarks/sparse-slots/src/main.mb) tested
20,000 logical indices and allocation refusal. Both returned Ok(42) from
source, Wasmi, Wasmtime and Component. On Chromium 161.0.8219.4 eight
calls per page and Worker held 18 and 19 total pages respectively.

The task loop probe transfers an owned list through 1,024 tail calls
before issuing paired requests, including cancellation while waiting.
It returns Ok(42) across the four native paths. Eight calls each on
the Chromium page and Worker held 18 total pages with one fixed heap page.

| Core module | SHA-256 shared by native engines, page and Worker |
| --- | --- |
| Task tree | `6a52f6ff0ea745c3b9fc3bc6b8b90306f66b62c0d184b36046d3a50b1f451b09` |
| [Task loops](../../benchmarks/task-flow/src/main.mb) | `d5f85dc27961c22ec50c6b509d0575198d8eae0ef91b572bc2b0c8a9ea078e0a` |
| Sparse slots | `95d8d94ba126415ab069ff014f8b33234f91121c8a015e72a6f427a78f7af0d5` |

| Area | Working behavior | Boundary |
| --- | --- | --- |
| 1. Storage | [Checked optional slots](../../crates/memobits-core/portable/src/storage.mb) initialize after successful reserve and move owners out once. | Uses existing fallible List allocation. [DenseSlots](../../crates/memobits-core/portable/README.md#untagged-storage) uses an untagged live prefix. [SparseSlots](../../crates/memobits-core/portable/README.md#sparse-storage) uses one occupancy bit per logical index plus group descriptors. |
| 2. Collections | [Bounded ring, hash buckets and heap](../../crates/memobits-core/portable/README.md#2-opt-in-collections) support owner-preserving refusal. | Explicit ring growth is linear. [Policy-based hash tables](../../crates/memobits-core/portable/README.md#hash-policies) reserve dense rows and bucket space before exceeding load one. The embedded Queue still shifts. |
| 3. Loans | [Pair updates](../../crates/memobits-core/portable/README.md#3-checked-pair-access) and [List conflict paths](../../crates/memobits-cli/tests/loan_diagnostics_cli.rs) preserve exclusive access. | No arbitrary dynamic disjointness inference or escaping loans. |
| 4. Generics | [Owned generic record patterns](../../examples/guide/src/generics.mb) match declaration identity. Ranked dispatch works from a source dependency. | Method Self and [generic compound places](../../examples/guide/src/operators.mb) use ordinary conformance and loan checks. |
| 5. Traversal | [Streaming and reusable output](../../crates/memobits-core/portable/src/algorithms.mb) support early termination and reuse. | No general lazy iterator protocol. |
| 6. Tasks | [Agenda](../../crates/memobits-core/portable/src/events.mb) orders, cancels and drives [nested tasks](../../benchmarks/task-tree/src/main.mb) within a callback budget. | A host must provide time and wakeups. [Async functions](../language/rules.md#owned-asynchronous-tasks) use explicit polls without stack suspension or parallel execution. |
| 7. Errors | Bounded append checks before transfer. Fallible fold propagates errors. Context preserves an inline origin when adding a frame fails. | Infallible allocation can still trap. There is no recovery from arbitrary traps. |
| 8. Text | [Offset conversion](../../crates/memobits-core/portable/src/text.mb) checks UTF-8 and UTF-16 boundaries. | [Optional Unicode 17](../../crates/memobits-core/unicode/README.md) covers grapheme boundaries, four normalization forms, case conversion and folding. `try_push_str` handles refused growth. |
| 9. Compiler | [Editor snapshots](../language/lsp.md#revision-lifetime) reuse identical saves and parse tokens in one pass. | [Incremental sessions](../../crates/memobits-compiler/README.md#incremental-sessions) reuse parses, identical checked revisions, [checked bodies](../../crates/memobits-compiler/README.md#function-body-reuse), unchanged ownership analyses and emitted functions. CLI builds can reuse matching checked bodies and artifacts across processes with a [trusted disk cache](../../crates/memobits-compiler/README.md#wasm-body-cache). |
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
mb test --project crates/memobits-core/unicode/project.toml
mb test --project examples/guide/project.toml
cargo fmt --all -- --check
cargo test --locked --workspace --no-fail-fast
cargo test --locked -p memobits-cli --test fixed_memory_packages extended_fixed_workloads -- --ignored --test-threads=1
```

The portable package has 63 tests. See the [V3 checks](../development/core.md) for the extended corpus. The cross-engine probe also runs as
`portable_collection_imports_survive_fixed_heap_refusal` in the CLI suite.
Browser verification needs the separate Playwright command in the probe.
