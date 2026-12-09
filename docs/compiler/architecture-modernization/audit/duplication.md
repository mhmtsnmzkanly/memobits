# WP-01b — Concrete Duplication Audit

Date: 2026-12-09

## 1. Already Consolidated Before Phase 1
- `TerminatorKind::edges` & `TerminatorKind::for_each_operand` (`4c39903`): removed 6 duplicate helpers across `memobits-ir` and `memobits-ownership`.
- `borrowed_string_option_depth_in` & `borrowed_string_option_count_in` (`65e34f8`): centralized in `memobits-ir/src/type_queries.rs`, removing 6 duplicates across `memobits-wasm` and `memobits-cli`.
- `align_up` in `memobits-cli/src/component.rs` (`ec04b01`): removed 3 duplicates across `record_adapter.rs`, `variant_adapter.rs`, and `outcome.rs`.
- Thin facade splits completed for `memobits-project` (`7e74698`), `memobits-syntax` (`660ca95`, `7d30ba2`, `2929503`), and `memobits-entry-abi` (`16d8756`).

## 2. Remaining High-Value Duplication & Coupling Targets (Ranked)

1. **String-keyed builtin/method/operator re-dispatch (`memobits-resolve`, `memobits-analysis/src/types.rs`, `lower.rs`):**
   - **Evidence:** `types.rs` (11,582 LOC) and `lower.rs` (6,193 LOC) both inspect built-in method/intrinsic names and operator shapes.
   - **Proposed owner:** `WP-02a`–`WP-02d` (canonical `SymbolId`, `TypeId`, `IntrinsicId`, `OperatorKind` + typed facts consumed by `lower.rs`).
   - **Risk:** Medium; requires preserving exact lookup/shadowing precedence and diagnostic codes.

2. **Component adapter boilerplate (`crates/memobits-cli/src/component/`):**
   - **Evidence:** `list_adapter.rs` (3,623 LOC), `record_adapter.rs` (3,453 LOC), `variant_adapter.rs` (1,885 LOC), `outcome.rs` (1,589 LOC) share Wasm encoder patterns (`memarg`, `realloc`/copy helpers, canonical layout traversal).
   - **Proposed owner:** `WP-04c` / `WP-04d` (shared ABI shape & adapter helpers in `memobits-cli/src/component/`).
   - **Risk:** Low–Medium; well covered by component integration tests.

3. **Wasm backend monolith (`crates/memobits-wasm/src/lib.rs`, 9,736 LOC):**
   - **Evidence:** Layout calculation, function compilation, memory/string/list/box lowering, and entry metadata emission live in one file.
   - **Proposed owner:** `WP-04b` (split layout vs emission vs runtime helpers).
   - **Risk:** Low.

4. **Remaining `align_up` in `memobits-entry-abi`, `memobits-package-abi`, `memobits-wasm`:**
   - **Evidence:** 3 small copies (`error_fields.rs`, `package-abi/layout.rs`, `wasm/lib.rs`) with crate-boundary independence; keep separate unless a shared layout crate is justified (`README.md` §3).
