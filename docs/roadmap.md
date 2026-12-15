# Memobits roadmap and status

Status updated: 2026-12-15. This page answers three questions: what is
happening now, what comes next, and what is deliberately later. Binding
language rules live in [language/rules.md](language/rules.md); the
feature catalog is [language/feature-inventory.md](language/feature-inventory.md).
Completed stages and verification history are in the
[progress ledger](compiler/architecture-modernization/progress.md) and git history. It is a planning guide, not a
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
source of truth for package status. The [Core and collections plan](compiler/architecture-modernization/core-and-collections.md#next-steps)
records the current MEM-01 implementation and the next collection task.
Problems found by the stress-test programs come before architecture work.

| Package | State (2026-12-14) |
| --- | --- |
| WP-00 stabilize main | Merged |
| FW-00 regression baseline | Verified |
| FW-01 diagnostics and reference documents | Merged and closed (FW-01a–e) |
| FW-02 small additions | Verified locally (FW-02a–d): LANG-16, LANG-13 (casts, suffixes), LANG-15, COL-08 (`List::remove`/`List::insert`) |
| FW-03 language additions | Verified locally (FW-03a–d): LANG-10–12 and `char::from_u32` |
| FW-04a read-only ownership audit | Verified locally (see the progress ledger) |
| FW-04b ownership fix | Verified locally: dynamic-index `swap` for arrays and Lists; equal runtime indices are a no-op |
| FW-05 control flow and propagation | Verified locally: LANG-09 (`loop if`) and LANG-14 (postfix `?`) |
| FW-06 host and tooling | Verified locally: TOOL-04, TOOL-06, TOOL-07 and stdin extensions (see progress ledger) |
| FW-07 stress-test fixes | Verified locally, partial; remaining findings are recorded in the progress ledger |
| WP-07b library additions | Verified locally: `List::capacity`, `reserve`, `shrink`, and Queue/Set/Map |
| MEM-01 collection slices | Verified locally: implicit Core Queue/IntSet/IntMap and concrete integer/text Map/Set; source KeyIdentity/KeySet/KeyMap. Full acceptance remains open; see the Core and collections plan. |
| DG-1 / Phase 1–4 | DG-1 and Phase 1–4 work packages verified locally; Phase 5–6 deferred behind DG-2 |

## Work list

Owner-approved work, ordered from easier to harder. Where one item needs
another, the dependency comes first. Each language item still needs its
syntax, evaluation order, ownership, diagnostics and negative cases specified,
then guide tests, before it ships (see the
[2026-12-15 review](language/rules.md#15-accepted-not-implemented)).
The three tracks can proceed in parallel; within a track, follow the order.

### A. Compiler fixes and verification (do first)

1. Make Wasm output deterministic. The guide `--tests` artifact differs
   between runs: `memobits-wasm/src/module_encode.rs` iterates a `HashMap`
   when assigning indirect-call type indices, and a second hash-order
   dependency upstream swaps two locals (progress ledger, 2026-12-15).
2. Run the unverified gates on current `main`: the light
   (`--no-default-features`) build, the smoke script and remote CI.
3. Fix the TE018 IR validation gaps: a block tail that moves a block-local
   heap owner (`{ let x := pair(); x }`), a struct field
   `array<List<u32>, N>`, and a tail `[]` List literal as a function result.
4. Replace the lexical name scan in F38 error recovery with resolver
   `SymbolId` references, so that unrelated code with the same name is no
   longer skipped.
5. Review the remaining FW-07/F04 temporary receiver restrictions against the
   current tests.
6. If demand appears: an IR transport rule for tuples whose only heap owners
   are records, such as `(Note, i32)` (TE017/LE900 today).

### B. Language work

1. Float literal shorthand suffix `f` (`1.5f`).
2. Grouped bindings `let a := 1, b := 2;` (L04).
3. Multiple assignment `a, b = b, a;` (L05), after 2.
4. Labelled loops and targeted `break`/`continue` (L08).
5. Increment and decrement updates.
6. Stepped and reversed ranges in loop headers, then range values (L09).
7. Contextual nominal enum unit variants; payload variants later.
8. Value and construction syntax for bodyless types (TYPE-04).
9. Struct field default values (IDEA-05).
10. Named arguments (L01), then default parameter values (L02).
11. Optional coalescing `??` (L14), then optional member access `?.` (L15).
12. Interpolation beyond plain identifiers (L19).
13. Contextual record literals versus blocks, with the `$` fallback only if
    needed (TYPE-06).
14. Module re-export (L24).
15. Spread in collection construction (L17), then comprehensions (L18).
    Needs 6 (ranges) and the iteration step of the collection queue.
16. Collections, continuing the
    [collection next steps](compiler/architecture-modernization/core-and-collections.md#next-steps)
    queue (L21, L22): scoped mutable access, general equality, hashing,
    iteration, ordering, measurement and MEM-01 acceptance.
17. Byte views, cursors and endian-aware reads and writes (L23). Needs the
    slice and iteration parts of 16.
18. Project manifest per host, host capability permissions, self-describing
    artifacts and the command-line changes, as accepted in the
    [language rules](language/rules.md#15-accepted-not-implemented). Needs the
    header and manifest format research item first. Then [Stage 5 S5-2c](compiler/architecture-modernization/work-packages.md)
    capabilities chosen from concrete applications.

### C. Tooling

1. LSP URI and workspace consistency, then rename, formatting, references
   and semantic tokens (L26, WP-07c).

### D. Architecture and optimization (last)

1. Remaining string-keyed dispatch in analysis, where it is real
   duplication (see the progress ledger, 2026-12-15).
2. CORE-04 common APIs: inventory each family before adding anything.
3. Physical core and alloc library sources and a trusted intrinsic
   declaration mechanism (Phase 6, behind decision gate DG-2).
4. Optimization passes (Phase 5, behind DG-2): pass pipeline and effect
   model first, then constant folding, dead code, inlining, bounds checks,
   copy and allocation elimination, tail calls. Preserve trap order and
   compare against the baseline measurements.
5. Repeat the WP-09 final review at the final revision.

## Research list

Investigate and bring a recommendation; nothing here is accepted.

| Topic | Question |
| --- | --- |
| Function-local `static` (from IDEA-04) | What are the costs: initialization order, storage duration, reentrancy, test isolation, Wasm globals versus memory? Adopt if the disadvantages are small. |
| Wasm header and external manifest format | Which encoding for the artifact header (a custom section) and the external `<name>.json` manifest: JSON, a compact binary format (CBOR, postcard) or a custom one? Criteria: deterministic bytes, versioning, size, a Rust serde implementation, readability by other hosts, and keeping today's `memobits.*` sections separate or merging them. |
| Permission check timing | Is the granted capability set fixed once at start (recommended, deterministic) or checked per call? How does a `required` capability avoid returning an error value? |
| `readonly` struct fields (from IDEA-05) | What does it add over private fields with accessor functions? |
| `on_panic` host hook (IDEA-11) | Is there a real use case? A trapped instance must never resume. |
| Allocation policies per module or scope (M02) | Precedence and inheritance; a nested scope must not loosen `alloc = false`. |
| Transitive effect model (M03) | Conservative effect summaries over the call graph (allocation, release, host calls, traps), including generics, closures, indirect and imported calls. Prerequisite for M02 and useful for the optimizer. |

## On hold

- JSON, a browser/JavaScript host, richer file, network and time APIs, remote
  package distribution (L25). These need concrete consumers and security
  contracts.
- Tasks and parallel execution (IDEA-10): too early.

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
