# WP-01b — Feature Flow Audit

Date: 2026-12-09
Scope: End-to-end trace of representative language features across `syntax -> resolve -> analysis -> ir -> ownership -> wasm -> runtime/cli`.

## Summary of Findings

1. **Syntax (`memobits-syntax`):** Pure AST + spans; modularized into `lexer.rs`, `interpolation.rs`, `ast.rs`, `parser/{mod,types,stmts,patterns,exprs}.rs`, `items.rs`, and `format.rs`.
2. **Resolution (`memobits-resolve`):** Handles lexical scopes, module/package imports, virtual modules (`alloc::List`, `alloc::Box`, host profiles), and constant evaluation (`consts.rs`), keyed mostly by string names/paths.
3. **Type Checking & Lowering (`memobits-analysis`):**
   - `types.rs` (11,582 LOC) resolves types, interfaces, generics, built-in methods (`len`, `find`, `push`, `pop`, `replace`, `swap`), and operators (`+`, `==`, `<`).
   - `lower.rs` (6,193 LOC) lowers AST to `memobits-ir`, but still re-inspects several name/builtin cases directly rather than consuming a single typed-fact table from `types.rs`.
4. **IR & Ownership (`memobits-ir`, `memobits-ownership`):**
   - Independent defense-in-depth gates (`Program::validate()` and `memobits_ownership::check_ownership()`).
   - Detailed loan/liveness/place/swap trace recorded in [`ownership-slice.md`](ownership-slice.md).
5. **Backend & Component Adapters (`memobits-wasm`, `memobits-cli/src/component/`):**
   - `memobits-wasm/src/lib.rs` (9,736 LOC) handles internal memory layout, checked arithmetic, string/list/box runtime emission, and `memobits.entry` metadata.
   - `memobits-cli/src/component/` duplicates canonical ABI layout/realloc/copy helpers across `list_adapter.rs`, `record_adapter.rs`, `variant_adapter.rs`, and `outcome.rs`.

## Representative Traces

| Feature | Syntax | Resolve | Analysis (`types.rs` -> `lower.rs`) | IR & Ownership | Wasm / Runtime |
| --- | --- | --- | --- | --- | --- |
| `assert(cond)` | Call expr | Built-in scope | Typed as `bool -> ()` | Trap/check marker | Checked trap + trap record |
| `swap(xs[i], xs[j])` | Call expr | Built-in | `explicit_swap` / `lower_swap` | `ElementAddr(Share)` x2 + `SwapPlaces` | Bytewise scratch exchange (FW-04b safe no-op for `i == j`) |
| `List::push/pop` | Method call | `alloc::List` | Built-in list method dispatch | `ListPush`/`ListPop` IR ops | Allocator-backed guest buffer |
| `Box<T>?` release | Core type + `Box::new` | Core `Box` (legacy `alloc::Box` path) | Recursive owner check | `Box` ownership & scope drop | Iterative drop loop |
| `try e else { ... }` | `try_parts` / `try_match` | Scopes | Outcome typing (`T ! E`, `T?`) | Tagged switch + cleanup | Tagged result layout |
| Nominal `Add` / `+` | `ExprKind::Binary` | Interface in scope | Primitive checked op vs interface dispatch | `BinaryOp` vs `Call` | Native Wasm op vs lowered call |
