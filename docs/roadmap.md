# Memobits roadmap and status

Status updated: 2026-12-11. This page answers three questions: what is
happening now, what comes next, and what is deliberately later. Binding
language rules live in [language/decisions.md](language/decisions.md); the
feature catalog is [language/feature-inventory.md](language/feature-inventory.md).
Completed stages, verification history and the earlier P1–P3 priority tables
are in the [status archive](status-archive.md). It is a planning guide, not a
release schedule or a promise that every open idea will be implemented.

Memobits compiles programs to WebAssembly. `mb run` and `mb test` use Wasmi;
`mb exec` uses Wasmtime. Components, local source and binary package graphs,
private package metadata and a bounded CLI console profile are experimental
interfaces, not stable cross-language ABIs (see the
[Component contract](language/component-model-contract.md) and the
[package dependency contract](language/package-dependencies.md)).

## Now

The work follows the [modernization plan](compiler/architecture-modernization/README.md);
the [progress ledger](compiler/architecture-modernization/progress.md) is the
source of truth for package status. Problems found by the stress-test programs
come before architecture work.

| Package | State (2026-12-11) |
| --- | --- |
| WP-00 stabilize main | Merged |
| FW-00 regression baseline | Verified |
| FW-01 diagnostics and reference documents | Merged and closed (FW-01a–e) |
| FW-02 small additions | Verified locally (FW-02a–d): LANG-16, LANG-13 (casts, suffixes), LANG-15, COL-08 (`List::remove`/`List::insert`) |
| FW-03 language additions | Verified locally (FW-03a–d): LANG-10–12 and `char::from_u32` |
| FW-04a read-only ownership audit | Verified locally (`audit/ownership-slice.md`) |
| FW-04b ownership fix | Verified locally: dynamic-index `swap` for arrays and Lists; equal runtime indices are a no-op |
| FW-05 control flow and propagation | Verified locally: LANG-09 (`loop if`) and LANG-14 (postfix `?`) |
| FW-06 host and tooling | Verified locally: TOOL-04, TOOL-06, TOOL-07 and stdin extensions (see progress ledger) |
| FW-07 stress-test fixes | Verified locally, partial; remaining findings are recorded in the progress ledger |
| WP-07b library additions | Verified locally: `List::capacity`, `reserve`, `shrink`, and Queue/Set/Map |
| DG-1 / Phase 1–4 | DG-1 and Phase 1–4 work packages verified locally; Phase 5–6 deferred behind DG-2 |

## Next

1. Push the corrected `d1_cleanup` expectation and confirm the reported CI
   failure is cleared. The regression test covers distinct and equal runtime
   indices and passes locally.
2. Use the [progress ledger](compiler/architecture-modernization/progress.md)
   for the next architecture or stress-test item; do not restart completed FW
   work packages.

## Later or conditional

- Architecture phases 1–4: only if DG-1 justifies them.
- Optimization (phase 5) and standard-library layering (phase 6): deferred
  behind DG-2, an owner decision.
- Stage 5 S5-2c host capabilities: choose from concrete applications; file
  access stays deferred until an application demonstrates the need. The
  current CSV host-input path uses a Component `string` parameter; console
  text input offers `read_scalar`, `read_line() -> string?` (alloc layer) and
  alloc-free `read_into` / `read_line_into` buffers read through `view_str`.
- Deferred language ideas (`after`, `@no_alloc`, Map/Set and others) are
  tracked in [decisions](language/decisions.md#review-of-pending-language-ideas-2026-12-07).

## Known open items

- Accepted language directions that are not implemented yet: function-result
  `defaults` (LANG-06). The 2026-12-07 review added LANG-10 to LANG-16 (all
  recorded shipped work is reflected in the feature inventory), COL-08,
  OWN-08 and TOOL-04 to TOOL-07 (see
  [decisions](language/decisions.md#review-of-pending-language-ideas-2026-12-07)).
  Completed order (see the [modernization plan](compiler/architecture-modernization/README.md)):
  WP-00 stabilization, then Phase F (FW-00 to FW-07: diagnostics and reference
  documents, small additions, enum and constructor work, ownership fixes,
  `loop if` and `?`, host and tooling), then the findings review gate DG-1, and
  only then architecture work that the audit justifies.
- Integer APIs include `overflowing_add`, `overflowing_sub`,
  `overflowing_mul` and `overflowing_neg`, returning the wrapping value and an
  overflow flag, plus `pow(u32)` with checked overflow and signed-integer
  `abs()` with minimum-value overflow checks, and modulo-width `rotate_left`
  and `rotate_right`, plus `count_ones`, `count_zeros`, `leading_zeros`,
  `trailing_zeros`, `leading_ones`, and `trailing_ones`, returning `u32`.
- Borrowed String Option results are available for internal functions with an
  explicit `from` source, including function-value calls and branch joins.
  Nested Option chains preserve the source loan in source and core Wasm.
  Library Components copy borrowed views into owned WIT options, including
  nested chains, with canonical cleanup. Binary package core Wasm calls use
  versioned source metadata and rehome nested Option descriptors to the
  caller's original String, including record fields, fixed arrays, and a
  selected custom enum payload. Untyped raw Wasm conventions remain open.
- Additional WIT host capabilities and broader Component Model support remain
  open beyond the shipped scalar, string, list, record, enum, array and outcome
  slices.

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
