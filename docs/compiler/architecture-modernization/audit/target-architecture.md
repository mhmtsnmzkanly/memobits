# WP-01d — Target Architecture and Migration Decision Record

Date: 2026-12-09
Inputs: [`inventory.md`](inventory.md), [`feature-flow.md`](feature-flow.md), [`duplication.md`](duplication.md), [`baseline.md`](baseline.md), [`ownership-slice.md`](ownership-slice.md).

## 1. Approach Decision
- **Incremental evolution over rewrite:** Preserve the 12-crate DAG (`inventory.md` §3) and all existing diagnostics/tests. Evolve internal contracts package-by-package.
- **No new crates needed right now:** The normal dependency graph is already cycle-free; shared queries belong in `memobits-ir` or `memobits-project` rather than introducing new crates prematurely.

## 2. Ranked Phase 2–4 Scope (Justified by Measured Evidence)

| Priority | Package | Measured Justification |
| --- | --- | --- |
| 1 | `WP-02a`–`02d` (Compiler foundation) | `types.rs` (11,582 LOC) and `lower.rs` (6,193 LOC) duplicate name/builtin/operator resolution; canonical `SymbolId`/`TypeId`/`IntrinsicId` + typed facts directly reduce coupling. |
| 2 | `WP-03a`–`03d` (Frontend refactoring) | Split `types.rs` and `lower.rs` around typed facts once `WP-02*` contracts exist. |
| 3 | `WP-04b` (Wasm emission split) | `memobits-wasm/src/lib.rs` is 9,736 LOC in a single file; separating layout, emission, and runtime helpers improves maintainability without changing Wasm output. |
| 4 | `WP-04c`–`04d` (Component adapters) | `list_adapter.rs` (3,623 LOC), `record_adapter.rs` (3,453 LOC), `variant_adapter.rs` (1,885 LOC), `outcome.rs` (1,589 LOC) share canonical ABI patterns. |
| 5 | `WP-04a`, `WP-04e` (IR/ownership & runtime bridges) | Lower priority; `memobits-ownership` and `memobits-runtime` already have clear module boundaries. |

## 3. Deferred Behind `DG-2`
- **Phase 5 (`WP-05a`–`05e`, Optimization engine):** Deferred until an explicit `DG-2` owner decision backed by measured guest execution/size bottlenecks.
- **Phase 6 (`WP-06a`–`06d`, Physical standard library):** Deferred until `DG-2` confirms virtual module duplication justifies physical `library/core` and `library/alloc` loading.
