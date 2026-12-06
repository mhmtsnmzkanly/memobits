# Remaining work and priorities

Status updated: 2026-12-06. This document is a planning guide for contributors
who are new to Memobits. It summarizes current remaining work and suggests an order. It
is not a release schedule or a promise that every open idea will be implemented.
The [roadmap](roadmap.md) records project status, the
[feature inventory](design/feature-inventory.md) describes individual features
and decisions, and the [Component Model contract](design/component-model-contract.md)
explains the external interface boundaries.

## Context

Memobits compiles programs to WebAssembly. `mb run` and `mb test` use Wasmi;
`mb exec` uses Wasmtime. The repository supports experimental Components,
local source and binary package graphs, private package metadata, and a bounded
CLI console profile. Component and package boundaries support the scalar,
String, List, record, enum, array, outcome, and borrowed String result shapes
listed in the [Component contract](design/component-model-contract.md) and
[package dependency contract](design/package-dependencies.md). These remain
experimental interfaces, not stable cross-language ABIs. The next roadmap item
is to select additional host capabilities only when a concrete application
needs them; file access remains deferred.
## Proposed architecture work sequence

For the detailed agent-oriented modernization program, see
[Compiler Architecture Modernization](architecture-modernization/README.md).
It begins with CI stabilization and an architecture audit; the feature
priorities below remain useful for the existing language roadmap, but optional
new features should be sequenced after the applicable modernization gates.
This proposal does not mark any existing work as completed.

## Priority and estimates

**P1** delivers an end-to-end text workflow and a runnable example that exercises
it. **P2** extends the language and interoperability where those foundations
are available. **P3** covers larger design decisions and follow-on tooling.
Within a priority, the table gives the suggested order. A confirmed correctness
defect that blocks active work can be fixed in any phase.

Existing estimates are rough working days for one developer familiar with the
repository, including tests, review, and documentation. New items are left
unestimated until their scope is defined. Independent tasks can overlap.

## P1: Text input, output, and validation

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

## P2: Text processing and interoperability

The [ASCII Thompson NFA example](../examples/apps/regex/README.md) supports
multiple ranges per class, pattern escapes, and leftmost-longest substring
search with byte offsets. The [CSV example](../examples/apps/csv/README.md)
uses borrowed pieces and capacity-reusing `push_str` to decode doubled quotes.

| Work | Estimate | Dependencies and acceptance |
| --- | --- | --- |
| WIT lists and other aggregates | 15–30 days | Primitive-element and String-leaf lists through 16 nested `list` levels, public records with primitive, String, List and nested public record fields, unit enums, and enums with primitive, String, recursive List or supported record payloads are shipped. Direct non-empty fixed arrays of primitives, String, supported Lists, payload enums with primitive, String, supported List or supported public record payloads, and public records with supported fields, including nested arrays, map to nested WIT tuples with exactly the declared lengths and round-trip through the canonical ABI. Additional WIT host capabilities remain open. |
| Additional outcome and error forms | 5–12 days | Unit success payloads, derived errors with public primitive/String fields, nested public records with primitive/String leaves, fixed arrays of those values, recursive List fields with primitive or String leaves through sixteen levels, scalar application options through thirty-two nested levels, and unit- or shared-primitive-payload-enum Error fields are shipped through source, core Wasm and Component outcomes. Nested String/List allocations are retained until canonical post-return cleanup. ABI metadata v12 carries flattened record paths, tuple indices, recursive List descriptors/layouts, and unit/payload-enum Error descriptors and layouts while decoding v2–v11; WIT exposes declared nested error types/fields and preserves concrete identity. Options deeper than thirty-two levels remain open. |
| Local package dependencies — S5-3 | 15–30 days | The manifest contract and local `PackageGraph` loader are implemented. Core Wasm builds resolve and bundle direct and transitive source imports, preserve package identity for functions/types, and honor direct package-module extension visibility. Core library metadata v12 supports scalar signatures, empty-tuple parameters, owned String parameters/results, direct and nested borrowed String Option results, one borrowed Option field in record results, fixed arrays of borrowed Option chains, and one borrowed Option payload in a custom enum result, each with source/path/depth metadata; it supports recursive `List<T>` values with primitive or String leaves through 16 levels, nominal records/enums with canonical layouts, and fixed arrays with supported owned elements. Wasmi and Wasmtime deep-copy and clean records, enums, arrays, Lists, and nested String values across module memories; interfaces v1–v11 remain readable. Borrow/share parameters are copied into callee-owned temporaries and cleaned after return while caller ownership remains intact; borrowed Option chains, record fields, fixed-array elements, and active enum payloads are rehomed into caller source storage before temporary cleanup. Source, bundled and external sidecar call paths are covered through both engines. `external = true` source dependencies compile to package artifacts; nested external source and binary closures are flattened into SHA-256-validated sidecars with rollback-aware artifact replacement. See the [package dependency design](design/package-dependencies.md). |

## P3: Ownership design, distribution, and tooling

| Work | Estimate | Dependencies and acceptance |
| --- | --- | --- |
| Returning borrowed substring views | Partial | `-> (borrow string)? from parameter` supports direct and function-value calls, returned-view call chains, local Option chains, explicit early returns, `if`/`match` joins, and one borrowed Option nested through user-defined record fields and custom enum variant payloads in source and core Wasm. Direct borrowed results and one borrowed Option field in a public record result map to nested WIT options with canonical string ownership and `post-return` cleanup. WIT maps fixed arrays containing multiple borrowed Options to fixed-length tuples, and custom enum branches carrying borrowed Option chains to named variants with `option<string>` payloads. It assigns each present view its own caller-frame descriptor and releases each canonical string in `post-return`. Binary package metadata v12 carries one borrowed Option record field, fixed arrays of borrowed Option chains, and one custom enum payload with source/path/depth metadata; Wasmi and Wasmtime rehome these views into caller storage before temporary cleanup. Untyped raw Wasm conventions remain open. |
| Package distribution and reproducibility | First local slice complete | `memobits.lock` v1 records exact local identities, selected exports, edge-local bundled/sidecar policy, source input hashes and binary artifact hashes. `mb lock` refreshes atomically; `mb lock --check` verifies without writing; build/check/source run/test validate an existing lock, and `--locked` requires one. Remote fetching, registries, ranges and signatures remain deferred. See the [package dependency design](design/package-dependencies.md). |
| Language Server Protocol (LSP) — S5-4 | Initial slice shipped | A stdio JSON-RPC server now discovers one or more workspace roots, publishes syntax and in-memory semantic diagnostics, includes newly opened source modules in workspace resolution, follows same-module and direct/grouped/module-only imports plus visible function, closure, match-arm and expression-block declarations, filters completion to current/imported modules plus visible locals, applies full or ranged document changes, and supports cancellable asynchronous definition/completion requests. See [LSP design](design/lsp.md). |
| Other WIT host capabilities — S5-2c | 3–8 days per capability | Choose capabilities from concrete applications, including file access if needed. Each needs a contract, host implementation, import validation, and tests for supported execution modes. |
| Known language and ownership gaps | 1–8 days per slice | A consuming `self` method may move a direct field after its receiver is destructured into owned locals. Borrowed/shared receivers and nested partial moves remain gated. Verify move, loan, and cleanup behavior for each additional fix. |
| Language ergonomics and tooling | 2–10 days per slice | Explicit type and const arguments on generic free-function and method calls are implemented as `callee<T, 4>(...)`; generic interface and inherent methods support method-level bounds and inference. Integer range, nominal struct and finite f32/f64 equality patterns are implemented with validation and source/Wasm lowering. Interpolation has bounded width, alignment, fill, integer binary/octal/lowercase/uppercase-hex radix, alternate prefixes, sign-aware numeric zero padding and fixed float precision. Integer helper APIs now include Rust-compatible bit counts. `mb fmt` breaks long member chains at `.`; individual string literal tokens stay intact and may exceed the configured width. |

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
