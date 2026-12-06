# Memobits roadmap and status

Status updated: 2026-12-06. This page records completed work and the next development stages.
Binding language rules live in [design/decisions.md](design/decisions.md); the
feature catalog is [design/feature-inventory.md](design/feature-inventory.md).
For an introduction to the remaining work, priorities, and rough estimates, see
[remaining work and priorities](remaining-work.md).

## Completed

| Stage | Contents |
| --- | --- |
| Launch manifest | S1/S2, N1–N4, M1, I1, G1, G2, OP1, D1, D2, D3, C1, H1 ([manifest](design/launch-manifest.md), [report](history/launch-report-2026-11-23.md)) |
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

See the [agent execution plan](architecture-modernization/README.md),
[work packages](architecture-modernization/work-packages.md), and
[progress ledger](architecture-modernization/progress.md). Stabilize main
first, audit existing architecture, and incrementally improve shared semantic,
ABI/runtime, optimization and library infrastructure before resuming optional
feature expansion. This is a planning program, not completed implementation
or a change to accepted language rules. The Stage 5 items below remain open.

## Next: Stage 5 (outside world)

1. **S5-2c host capabilities** — choose additional capabilities from concrete
   applications and define their contracts, implementations and execution-mode
   coverage. The bounded CLI console profile is already implemented. The current
   CSV host-input path uses a Component `string` parameter, and the text workflow
   uses console scalar I/O; no current example requires another host capability.
   File access stays deferred until an application demonstrates that need.

## Known open items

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
[docs/tools/equivalence.sh](tools/equivalence.sh) where behavior had to be
preserved, and committed only after a full green workspace run. The working
log is [history/development-log.md](history/development-log.md) and the
detailed per-step record is [history/launch-progress.md](history/launch-progress.md).
