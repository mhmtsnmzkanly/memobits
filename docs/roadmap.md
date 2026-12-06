# Memobits roadmap and status

Status updated: 2026-12-06. This page records completed work and the next development stages.
Binding language rules live in [language/decisions.md](language/decisions.md); the
feature catalog is [language/feature-inventory.md](language/feature-inventory.md).
Remaining work, priorities and rough estimates are in the last section,
[Remaining work and priorities](#remaining-work-and-priorities).

## Completed

| Stage | Contents |
| --- | --- |
| Launch manifest | S1/S2, N1–N4, M1, I1, G1, G2, OP1, D1, D2, D3, C1, H1 (the launch manifest is archived in git history: `docs/design/launch-manifest.md` at commit `7e4a3f9`) |
| Spelling | `bool`, `char`, `array<T, N>`, `T?`, `T ! E`, `T ?! E`; old spellings rejected; nested patterns |
| Stage 2 | `test fn` / `assert` / `mb test`; alloc layer (`use alloc::List;`, `[build] alloc`); owned elements in arrays and Lists; `replace` / `swap`; owner cleanup |
| Stage 3 | owner `if`/`match` values, `try … else`, range loops, string interpolation (incl. floats), `const`, integer APIs for all widths, literal/constant/or/`@` patterns and guards, `~`, `Self` |
| Stage 4 | function values, anonymous functions, `borrow fn` / `share fn` closures, owned closures, `var fn`, multi-parameter generics with `where`, method generics, `Box<T>` with iterative release and consuming nested patterns, whole-owner reassignment |
| Backend | size-class guest allocator |
| Stage 5 step 1 | `mb fmt` |
| Stage 5 step 2a | `mb exec` for core Wasm via Wasmtime, with tested engine parity for supported artifacts; Wasmi remains the `run`/`test` engine |
| Stage 5 step 2b, first slices | Scalar and direct String application/library components, including owned String parameters and String results through the UTF-8 canonical ABI; direct `List<T>` parameters and results for primitive `T` and `String` with recursive guest-owned copies and canonical input/post-return cleanup through 16 nested levels; public, non-generic records with primitive, String, primitive-element List, String-element List, recursively nested List fields through 16 levels, and recursively nested public record fields; public, non-generic enums with unit cases, one primitive payload per case, String payload cases, recursive primitive/String List payloads through the supported 16-level boundary (List payload cases share one WIT List type), or one public record payload type with the record adapter's supported primitive, String, List and nested-record fields; fixed arrays of primitive, String, supported List, unit enums, primitive-payload enums, String-payload enums, supported List-payload enums, supported record-payload enums, and supported public record values map to nested fixed-length WIT tuples and preserve each declared length, with canonical ownership cleanup for String/List values; primitive application `T?` and scalar nested options through thirty-two levels as recursively nested WIT `option` types, and `T ! Error` / `T ?! Error` with bool, char, integer or float `T`, plus Unit success and root or derived errors with public primitive/String fields, nested public records with primitive/String leaves, fixed arrays of those values, recursive Lists with primitive or String leaves through sixteen levels, and unit- or shared-primitive-payload-enum fields with names, discriminants and active payloads preserved. Core Wasm and Component library exports additionally support primitive `T?`, `T ! Error` and `T ?! Error` with owned scalar parameters, including Unit success and those errors; ABI metadata v12 records nested Error leaf paths (including tuple indices), List element types and depth, enum case descriptors and layouts, and nested-option depth while preserving identity across the Component boundary and reading v2–v11. Library Component exports also support `(borrow string)? from string_parameter` as an owned WIT `option<string>` result, one such borrowed Option field in a public record result, fixed arrays containing multiple borrowed Options as fixed-length WIT tuples, and custom enum variant payloads, each with caller-frame descriptors and canonical `post-return` cleanup, all with UTF-8 boundary validation. Components accept up to 16 flattened canonical parameters. Options deeper than thirty-two levels and additional host capabilities remain gated |
| Stage 5 step 2c, first slice | CLI console capabilities through WIT imports: integer output, Unicode scalar input and output, EOF and UTF-8 error behavior |
| Stage 5 step 3 | Local source and binary package graphs, package identity preservation, metadata v10, borrowed/shared argument copies with callee cleanup, nested borrowed String Option results rehomed into caller source storage, borrowed String Option fields in record results carried through package ABI metadata and rehomed in Wasmi/Wasmtime, borrowed String Option arrays carried through package ABI v11, borrowed String Option custom-enum payload results carried through package ABI v12, and flattened hash-checked external sidecars for source and binary dependencies |
| Stage 5 step 4 | Initial stdio LSP with in-memory diagnostics, module-aware navigation/completion, lexical scopes including match arms/closures/blocks, multiple workspace roots, and cancellable async definition/completion requests |
| Text workflow | UTF-8 search and splitting, local borrowed substring views, capacity-reusing `push_str`, CSV scanning and decoding, and bounded ASCII regex search |
| Ownership | Named `array<string, N>` values can move into struct fields and be read through those fields |
| Numeric APIs | Integer overflowing operations, checked power, signed absolute value, modulo-width rotations, and all six Rust-compatible integer bit-count methods across eight integer widths |
| Formatter follow-up | Long member chains break before each selector; long string literals remain byte-for-byte intact and may exceed the line width |

The last recorded locked workspace run after package ABI v12 passed. The guide
contains 187 runnable source tests. Its source, standalone core Wasm and
Component runs each return `Result: Ok(i32(42))`.

The earlier 2026-11-29 Component verification recorded 1,666 passing
workspace tests and 806 passing CLI tests with default features disabled.
Parameterized library option/outcome exports are
covered by Component API tests. The Component API test accepts 16 scalar
parameters; the adjacent negative test rejects 17 and preserves existing output.
Library Component tests also cover normalized-name and `types` collisions,
byte-identical repeated builds, and runtime rejection of a mismatched outcome
metadata marker.

The 2026-12-04 WIT aggregate slices add public record round trips with multiple
primitive, String, primitive-element List, String-element List, nested List,
and nested public-record fields; public unit-only enum round trips; and
primitive- and String-payload enum round trips. Tests cover repeated Wasmtime
calls, ownership cleanup, 16-level acceptance and 17-level rejection, private
and unsupported-shape rejection, normalized field/case collisions, and
preserving existing artifacts on failure.
Full locked workspace verification after the Unit-outcome change passed with
336 CLI tests and all 170 guide tests. The scalar nested-option follow-up passes
all 53 Component CLI tests, the entry ABI and runtime nested-option tests,
14 feature-disabled Component CLI tests, and the feature-disabled workspace
check.

Recursive list adapters now support primitive and `String` leaves through 16
nested `List` levels. Generated adapters recursively copy canonical input
buffers into guest-owned descriptors, release transferred input allocations,
lift guest results into canonical list values, and recursively clean result
allocations during post-return. Wasmtime tests cover depths four and sixteen,
empty nested lists, `u32` boundaries, empty and multibyte strings, repeated
calls, and rejection beyond the 16-level boundary.

The outcome follow-up adds Unit successes to `T ! Error` for application and
library results. ABI metadata v12 carries nested Error leaf paths, fixed-array
indices, recursive List descriptors with element types and depth, and unit- and
primitive-payload-enum Error fields with case names, payload types and layouts
alongside nested-option depth; it reads v2–v11 artifacts. WIT uses
`result<_, error>`.
Scalar application options through thirty-two levels map recursively to WIT `option`;
v3 metadata remains restricted to its original two-level i32 shape. Component tests cover
source/core/Component parity for Unit, i64, u8 and f64 outcomes and nested
options.

Consuming methods may move a direct field from an owned `self` receiver. The
lowering destructures all fields into fresh locals at method entry, so unused
owners follow normal cleanup. Borrowed/shared receivers and nested projections
remain rejected. A 4096-iteration String-owner test passes in source and Wasm
with the Wasm memory capped to one page above its initial size.

Interpolation supports bounded minimum-width formatting: default/right, left
and center alignment, space or zero fill, and UTF-8 byte widths through 1024.
Source/Wasm parity covers integers, floats, bool, char and multibyte Strings;
constant values fold with the same padding, and repeated padded Strings pass
under a one-page memory cap.

Borrowed `String?` results with an explicit `from` source now pass through
internal function values and `if`/`match` joins. Ownership analysis carries
their source loans across those paths; guide and allocation-free examples cover
the behavior. Library Component exports map borrowed result shapes, including
nested chains, to owned WIT `option<string>` values: the adapter copies the view before return,
validates UTF-8 boundaries in the core function, and cleans transferred inputs,
temporary descriptors, and returned canonical strings through `post-return`.
Binary package core Wasm calls now also support this result shape through
versioned package metadata; the bridge retargets the descriptor to the caller's
source before cleaning its temporary copy. Nested Option chains of borrowed
String results now cross source, core Wasm, Component and binary package
boundaries, with
canonical WIT option nesting and post-return cleanup. Binary package interface
v9 records the Option depth and preserves the source relation in both Wasmi and
Wasmtime. v10 records one borrowed Option field path and depth for record
results; v11 records borrowed Option array depth and length; v12 records a
custom enum's selected variant payload, Option depth and source parameter. The
bridge rehomes an active result view into caller source storage before cleaning
callee temporaries. Source, core Wasm, WIT Component and binary package results
now preserve borrowed Options in custom enum variant payloads; untyped raw Wasm
conventions remain open.

Local package reproducibility now has `memobits.lock` v1. `mb lock` refreshes
it atomically, `mb lock --check` verifies it, and build/check/source run/test
validate an existing lock. `--locked` requires a current lock. Source inputs
and binary artifacts are hashed, with each dependency edge retaining its
selected exports and bundled/sidecar choice.

## Proposed intermediate program: compiler architecture modernization

See the [agent execution plan](compiler/architecture-modernization/README.md),
[work packages](compiler/architecture-modernization/work-packages.md), and
[progress ledger](compiler/architecture-modernization/progress.md). Stabilize main
first, fix the problems found by the stress-test programs and ship the accepted
additions (Phase F), then audit and improve shared semantic and ABI/runtime
infrastructure only where evidence justifies it. Optimization and library
layering are deferred behind a decision gate. This is a planning program, not completed implementation
or a change to accepted language rules. The Stage 5 items below remain open.

## Next: Stage 5 (outside world)

1. **S5-2c host capabilities** — choose additional capabilities from concrete
   applications and define their contracts, implementations and execution-mode
   coverage. The bounded CLI console profile is already implemented. The current
   CSV host-input path uses a Component `string` parameter, and the text workflow
   uses console scalar I/O; no current example requires another host capability.
   File access stays deferred until an application demonstrates that need.

## Known open items

- Accepted language directions that are not implemented yet: conditional loops,
  `loop if condition { ... }` (LANG-09, accepted 2026-12-07), and function-result
  `defaults` (LANG-06). The 2026-12-07 review added LANG-10 to LANG-16, COL-08,
  OWN-08 and TOOL-04 to TOOL-07 (see
  [decisions](language/decisions.md#review-of-pending-language-ideas-2026-12-07)).
  Planned order (see the [modernization plan](compiler/architecture-modernization/README.md)):
  WP-00 stabilization, then Phase F (FW-00 to FW-06: diagnostics and reference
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

## How work was done

Each step had an explicit plan, was implemented with focused and capped-memory
tests, verified against the previous build with
[docs/compiler/tools/equivalence.sh](compiler/tools/equivalence.sh) where behavior had to be
preserved, and committed only after a full green workspace run. The working
log and the detailed per-step record were removed from the tree; they remain
in git history (last present at commit `7e4a3f9`, under `docs/history/`).

## Remaining work and priorities

Status updated: 2026-12-06. This section is a planning guide for contributors
who are new to Memobits. It summarizes current remaining work and suggests an order. It
is not a release schedule or a promise that every open idea will be implemented.
The sections above record project status, the
[feature inventory](language/feature-inventory.md) describes individual features
and decisions, and the [Component Model contract](language/component-model-contract.md)
explains the external interface boundaries.


### Context

Memobits compiles programs to WebAssembly. `mb run` and `mb test` use Wasmi;
`mb exec` uses Wasmtime. The repository supports experimental Components,
local source and binary package graphs, private package metadata, and a bounded
CLI console profile. Component and package boundaries support the scalar,
String, List, record, enum, array, outcome, and borrowed String result shapes
listed in the [Component contract](language/component-model-contract.md) and
[package dependency contract](language/package-dependencies.md). These remain
experimental interfaces, not stable cross-language ABIs. The next roadmap item
is to select additional host capabilities only when a concrete application
needs them; file access remains deferred.
### Proposed architecture work sequence

For the detailed agent-oriented modernization program, see
[Compiler Architecture Modernization](compiler/architecture-modernization/README.md).
It begins with CI stabilization and an architecture audit; the feature
priorities below remain useful for the existing language roadmap, but optional
new features should be sequenced after the applicable modernization gates.
This proposal does not mark any existing work as completed.

### Priority and estimates

**P1** delivers an end-to-end text workflow and a runnable example that exercises
it. **P2** extends the language and interoperability where those foundations
are available. **P3** covers larger design decisions and follow-on tooling.
Within a priority, the table gives the suggested order. A confirmed correctness
defect that blocks active work can be fixed in any phase.

Existing estimates are rough working days for one developer familiar with the
repository, including tests, review, and documentation. New items are left
unestimated until their scope is defined. Independent tasks can overlap.

### P1: Text input, output, and validation

The WIT `string` mapping is implemented for direct Component parameters and
results. It uses canonical UTF-8 lowering/lifting, copies inputs into owned
Memobits strings, releases transferred canonical input buffers, and runs the
canonical post-return hook to release returned strings. Component API tests
cover empty and multibyte text, repeated calls on one instance, and an input
allocation failure under a memory limit.

The CSV example now exports `count_fields_for_host(string) -> s32` from its
library Component. Hosts can pass their own UTF-8 CSV text to the existing
scanner; its API test covers quoted commas, CRLF, Unicode, trailing empty
fields, malformed input, and repeated calls.

The [text guide](../examples/guide/src/text.mb) already demonstrates string
escapes, multiline raw literals, UTF-8 traversal with `next_scalar`, owned
substrings with `slice`, read-only matching and search with `starts_with`,
`ends_with`, and `find`, delimiter-based field ranges with `split_next`, and
local borrowed subranges with `view`.
The [CSV example](../examples/apps/csv/README.md) scans embedded fixtures and
returns field spans. The host-supplied input path is available through the
Component text boundary.

CLI text input and output — S5-2c is implemented for standard input and output
through `read_scalar()` and `write_scalar(u32)`. The [text I/O example](../examples/apps/text-io/README.md)
and CLI integration tests cover EOF, Unicode, CRLF/LF preservation, final
unterminated input, invalid UTF-8 and truncated UTF-8 across source, core Wasm
and Component execution. File access remains a separate later host capability.

### P2: Text processing and interoperability

The [ASCII Thompson NFA example](../examples/apps/regex/README.md) supports
multiple ranges per class, pattern escapes, and leftmost-longest substring
search with byte offsets. The [CSV example](../examples/apps/csv/README.md)
uses borrowed pieces and capacity-reusing `push_str` to decode doubled quotes.

| Work | Estimate | Dependencies and acceptance |
| --- | --- | --- |
| WIT lists and other aggregates | 15–30 days | Primitive-element and String-leaf lists through 16 nested `list` levels, public records with primitive, String, List and nested public record fields, unit enums, and enums with primitive, String, recursive List or supported record payloads are shipped. Direct non-empty fixed arrays of primitives, String, supported Lists, payload enums with primitive, String, supported List or supported public record payloads, and public records with supported fields, including nested arrays, map to nested WIT tuples with exactly the declared lengths and round-trip through the canonical ABI. Additional WIT host capabilities remain open. |
| Additional outcome and error forms | 5–12 days | Unit success payloads, derived errors with public primitive/String fields, nested public records with primitive/String leaves, fixed arrays of those values, recursive List fields with primitive or String leaves through sixteen levels, scalar application options through thirty-two nested levels, and unit- or shared-primitive-payload-enum Error fields are shipped through source, core Wasm and Component outcomes. Nested String/List allocations are retained until canonical post-return cleanup. ABI metadata v12 carries flattened record paths, tuple indices, recursive List descriptors/layouts, and unit/payload-enum Error descriptors and layouts while decoding v2–v11; WIT exposes declared nested error types/fields and preserves concrete identity. Options deeper than thirty-two levels remain open. |
| Local package dependencies — S5-3 | 15–30 days | The manifest contract and local `PackageGraph` loader are implemented. Core Wasm builds resolve and bundle direct and transitive source imports, preserve package identity for functions/types, and honor direct package-module extension visibility. Core library metadata v12 supports scalar signatures, empty-tuple parameters, owned String parameters/results, direct and nested borrowed String Option results, one borrowed Option field in record results, fixed arrays of borrowed Option chains, and one borrowed Option payload in a custom enum result, each with source/path/depth metadata; it supports recursive `List<T>` values with primitive or String leaves through 16 levels, nominal records/enums with canonical layouts, and fixed arrays with supported owned elements. Wasmi and Wasmtime deep-copy and clean records, enums, arrays, Lists, and nested String values across module memories; interfaces v1–v11 remain readable. Borrow/share parameters are copied into callee-owned temporaries and cleaned after return while caller ownership remains intact; borrowed Option chains, record fields, fixed-array elements, and active enum payloads are rehomed into caller source storage before temporary cleanup. Source, bundled and external sidecar call paths are covered through both engines. `external = true` source dependencies compile to package artifacts; nested external source and binary closures are flattened into SHA-256-validated sidecars with rollback-aware artifact replacement. See the [package dependency design](language/package-dependencies.md). |

### P3: Ownership design, distribution, and tooling

| Work | Estimate | Dependencies and acceptance |
| --- | --- | --- |
| Returning borrowed substring views | Partial | `-> (borrow string)? from parameter` supports direct and function-value calls, returned-view call chains, local Option chains, explicit early returns, `if`/`match` joins, and one borrowed Option nested through user-defined record fields and custom enum variant payloads in source and core Wasm. Direct borrowed results and one borrowed Option field in a public record result map to nested WIT options with canonical string ownership and `post-return` cleanup. WIT maps fixed arrays containing multiple borrowed Options to fixed-length tuples, and custom enum branches carrying borrowed Option chains to named variants with `option<string>` payloads. It assigns each present view its own caller-frame descriptor and releases each canonical string in `post-return`. Binary package metadata v12 carries one borrowed Option record field, fixed arrays of borrowed Option chains, and one custom enum payload with source/path/depth metadata; Wasmi and Wasmtime rehome these views into caller storage before temporary cleanup. Untyped raw Wasm conventions remain open. |
| Package distribution and reproducibility | First local slice complete | `memobits.lock` v1 records exact local identities, selected exports, edge-local bundled/sidecar policy, source input hashes and binary artifact hashes. `mb lock` refreshes atomically; `mb lock --check` verifies without writing; build/check/source run/test validate an existing lock, and `--locked` requires one. Remote fetching, registries, ranges and signatures remain deferred. See the [package dependency design](language/package-dependencies.md). |
| Language Server Protocol (LSP) — S5-4 | Initial slice shipped | A stdio JSON-RPC server now discovers one or more workspace roots, publishes syntax and in-memory semantic diagnostics, includes newly opened source modules in workspace resolution, follows same-module and direct/grouped/module-only imports plus visible function, closure, match-arm and expression-block declarations, filters completion to current/imported modules plus visible locals, applies full or ranged document changes, and supports cancellable asynchronous definition/completion requests. See [LSP design](language/lsp.md). |
| Other WIT host capabilities — S5-2c | 3–8 days per capability | Choose capabilities from concrete applications, including file access if needed. Each needs a contract, host implementation, import validation, and tests for supported execution modes. |
| Known language and ownership gaps | 1–8 days per slice | A consuming `self` method may move a direct field after its receiver is destructured into owned locals. Borrowed/shared receivers and nested partial moves remain gated. Verify move, loan, and cleanup behavior for each additional fix. |
| Language ergonomics and tooling | 2–10 days per slice | Explicit type and const arguments on generic free-function and method calls are implemented as `callee<T, 4>(...)`; generic interface and inherent methods support method-level bounds and inference. Integer range, nominal struct and finite f32/f64 equality patterns are implemented with validation and source/Wasm lowering. Interpolation has bounded width, alignment, fill, integer binary/octal/lowercase/uppercase-hex radix, alternate prefixes, sign-aware numeric zero padding and fixed float precision. Integer helper APIs now include Rust-compatible bit counts. `mb fmt` breaks long member chains at `.`; individual string literal tokens stay intact and may exceed the configured width. |

### Decisions and verification that apply across slices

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
