# WP-01a — Workspace Inventory and Dependency Map

Date: 2026-12-09
Toolchain: `rustc 1.98.1`, `cargo 1.98.1`
Scope: All 12 workspace crates under `crates/`, production vs dev dependencies, and stage ownership. (The ownership slice was audited earlier in [`ownership-slice.md`](ownership-slice.md).)

## 1. Crate Inventory (Measured Live from `src/**/*.rs`)

| Crate | `src/*.rs` files | Source LOC | Normal Memobits deps | Dev Memobits deps | Stage responsibility |
| --- | ---: | ---: | --- | --- | --- |
| `memobits-diagnostics` | 1 | 308 | — | — | Diagnostic codes, severity, spans, human/JSON rendering |
| `memobits-entry-abi` | 5 | 1,846 | — | — | Private entry/library outcome wire metadata (`memobits.entry`) |
| `memobits-package-abi` | 6 | 4,407 | — | — | Typed package ABI schema, layout, codec, transport validation |
| `memobits-syntax` | 16 | 7,052 | `diagnostics` | — | Lexer, interpolation, recursive-descent parser, AST, formatter (`format.rs`) |
| `memobits-ir` | 22 | 8,445 | `diagnostics` | — | Typed CFG IR, structural/type/escape/scoped-string validation, `TerminatorKind` & `TypeDef` queries |
| `memobits-ownership` | 7 | 2,729 | `diagnostics`, `ir` | — | Move/availability, reference transport, and loan/borrow/share verification |
| `memobits-project` | 7 | 2,514 | `diagnostics`, `package-abi`, `syntax` | — | `project.toml` manifest, module discovery, dependency graph, package ABI bridge |
| `memobits-resolve` | 3 | 5,112 | `diagnostics`, `project`, `syntax` | — | Name/scope/visibility resolution, imports, virtual std/alloc modules, const eval |
| `memobits-runtime` | 5 | 7,094 | `entry-abi`, `package-abi` | — | Wasmi & Wasmtime engines, entry/component runners, CLI host profile bindings |
| `memobits-wasm` | 16 | 15,278 | `diagnostics`, `entry-abi`, `ir`, `ownership` | `analysis`, `syntax` | Wasm layout, checked emission, allocator layer, float/string formatting, entry metadata |
| `memobits-analysis` | 17 | 24,822 | `diagnostics`, `ir`, `project`, `resolve`, `syntax` | `ownership`, `package-abi`, `wasm` | Type checking, interface/generic specialization, IR lowering, source interpreter |
| `memobits-cli` | 25 | 18,489 | all 11 crates | — | `mb` CLI (`run`, `build`, `check`, `test`, `fmt`, `exec`), Component/WIT adapter, LSP |
| **Total** | **130** | **98,096** | — | — | — |

## 2. Largest Source Files (Monolith Hotspots)

- `crates/memobits-analysis/src/types.rs` (11,582 LOC) — type checking, interface dispatch, builtins, generics, consts
- `crates/memobits-wasm/src/lib.rs` (9,736 LOC) — Wasm module layout, function compilation, memory/string/list/box emission
- `crates/memobits-analysis/src/lower.rs` (6,193 LOC) — AST-to-IR lowering (re-inspecting some syntactic/name cases)
- `crates/memobits-cli/src/component/list_adapter.rs` (3,623 LOC) & `record_adapter.rs` (3,453 LOC) & `variant_adapter.rs` (1,885 LOC) — Canonical ABI component adapters
- `crates/memobits-runtime/src/lib.rs` (2,911 LOC) — shared runtime orchestration
- `crates/memobits-analysis/src/types/typetable.rs` (2,328 LOC)
- `crates/memobits-resolve/src/consts.rs` (2,282 LOC)

## 3. Production Dependency DAG

Normal dependencies form a strict DAG with zero cycles; the only cycle is in `dev-dependencies` (`memobits-analysis` <-> `memobits-wasm` for end-to-end tests).

```mermaid
flowchart TD
    D[memobits-diagnostics]
    EA[memobits-entry-abi]
    PA[memobits-package-abi]
    SY[memobits-syntax] --> D
    IR[memobits-ir] --> D
    OW[memobits-ownership] --> D
    OW --> IR
    PR[memobits-project] --> D
    PR --> PA
    PR --> SY
    RE[memobits-resolve] --> D
    RE --> PR
    RE --> SY
    RT[memobits-runtime] --> EA
    RT --> PA
    AN[memobits-analysis] --> D
    AN --> IR
    AN --> PR
    AN --> RE
    AN --> SY
    WA[memobits-wasm] --> D
    WA --> EA
    WA --> IR
    WA --> OW
    CL[memobits-cli] --> AN
    CL --> WA
    CL --> RT
    CL --> RE
    CL --> PR
    CL --> OW
    CL --> IR
    CL --> PA
    CL --> EA
    CL --> SY
    CL --> D
```
