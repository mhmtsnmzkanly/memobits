# Remaining work and priorities

This document is a planning guide for contributors who are new to Memobits. It
summarizes current remaining work and suggests an order. It
is not a release schedule or a promise that every open idea will be implemented.
The [roadmap](roadmap.md) records project status, the
[feature inventory](design/feature-inventory.md) describes individual features
and decisions, and the [Component Model contract](design/component-model-contract.md)
explains the external interface boundaries.

## Context

Memobits compiles programs to WebAssembly. `mb run` and `mb test` use the Wasmi
engine for development; `mb exec` uses Wasmtime to execute built artifacts.
The project can also build experimental WebAssembly Components, whose public
interfaces use WIT (WebAssembly Interface Types).

The current core Wasm and Component library boundaries support scalar
functions and library functions with owned scalar and `string` parameters;
Components also support direct `string` results through the canonical ABI and
library `(borrow string)? from parameter` results lifted as owned
`option<string>` values, including nested Option chains. Binary package core
Wasm calls preserve these borrowed results through source-aware descriptor
rehoming in both supported engines.
Components also map direct `List<T>` parameters and results to WIT `list<T>` for
primitive `T` and `String`, recursively through 16 nested list levels. Inputs
are copied into guest-owned storage, canonical input buffers are released at
each nesting level, and nested result elements are released after canonical
post-return. Nesting beyond 16 levels and other aggregate element types remain
open. Public, non-generic records with primitive, `String`, and primitive- or
String-element List fields map to named WIT records. All fields must be public, field names
must remain unique after WIT normalization, and the adapter copies values
between canonical records and guest-owned core storage. Record `String` fields
use canonical UTF-8 allocation and post-return cleanup. Primitive-element List
fields use canonical list lowering, guest-owned copies, and post-return
cleanup, including records that combine List, `List<String>`, and String fields.
Nested List or record fields and unsupported aggregate shapes remain gated.
Public non-generic unit-only enums map to WIT `enum` values. Payload enums map
to WIT `variant` when cases are unit-only, carry at most one primitive payload
with a shared canonical value type, carry String payloads, carry recursive
primitive/String List payloads through sixteen levels (with one shared WIT List
type across List cases), or carry one public record payload type with the
record adapter's supported fields.
The adapter converts compact guest tags and aligned payloads; String and List
payload ownership crosses through canonical allocations and result
`post-return` cleanup. Other owned or multi-value payload cases and other
aggregate element types remain open.
Primitive `T?`, `T ! Error` or `T ?! Error` results require primitive payloads
and root or supported derived `Error` values for both outcome forms. Derived
errors preserve public primitive and String fields, plus recursively nested
public records with primitive/String leaves, and concrete identity. Other
aggregate field shapes remain gated. Components accept up to 16
flattened canonical parameters. Application entries can also return primitive
`T?`, exactly
one-to-thirty-two-level scalar options, `T ! Error`, and `T ?! Error` values, with root or supported derived errors
for the two result forms. The CLI console profile reads and writes UTF-8
text as Unicode scalars. `read_scalar` returns `0x110000` at EOF, preserves CR
and LF, and traps on invalid or truncated UTF-8; `write_scalar` emits one scalar
without adding a line ending. Source, core Wasm and Component execution share
these host capabilities. These slices do not establish a stable external ABI
or complete the broader Component Model work.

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
| Local package dependencies — S5-3 | 15–30 days | The manifest contract and local `PackageGraph` loader are implemented. Core Wasm builds resolve and bundle direct and transitive source imports, preserve package identity for functions/types, and honor direct package-module extension visibility. Core library metadata v11 supports scalar signatures, empty-tuple parameters, owned String parameters/results, direct and nested borrowed String Option results, one borrowed Option field in a record result with source/depth/path metadata, fixed arrays of borrowed Option chains with source/depth/length metadata, recursive `List<T>` values with primitive or String leaves through 16 levels, nominal records/enums with canonical layouts, and fixed arrays with supported owned elements; it reads v1–v10 interfaces. Wasmi and Wasmtime deep-copy and clean records, enums, arrays, Lists, and nested String values across module memories. Borrow/share parameters for scalar and aggregate package values are copied into callee-owned temporaries and cleaned after return while caller ownership remains intact; borrowed String Option chains record fields and fixed-array elements are rehomed into caller source storage before temporary cleanup. Source, bundled and external sidecar call paths are covered through both engines. `external = true` source dependencies compile to package artifacts; nested external source and binary closures are flattened into SHA-256-validated sidecars with rollback-aware artifact replacement. See the [package dependency design](design/package-dependencies.md). |

## P3: Ownership design, distribution, and tooling

| Work | Estimate | Dependencies and acceptance |
| --- | --- | --- |
| Returning borrowed substring views | Partial | `-> (borrow string)? from parameter` supports direct and function-value calls, returned-view call chains, local Option chains, explicit early returns, `if`/`match` joins, and one borrowed Option nested through user-defined record fields and custom enum variant payloads in source and core Wasm. Direct borrowed results and one borrowed Option field in a public record result map to nested WIT options with canonical string ownership and `post-return` cleanup. WIT maps fixed arrays containing multiple borrowed Options to fixed-length tuples, and custom enum branches carrying borrowed Option chains to named variants with `option<string>` payloads. It assigns each present view its own caller-frame descriptor and releases each canonical string in `post-return`. Binary package metadata v11 carries one borrowed Option record field with source/depth/path metadata and fixed arrays of borrowed Option chains with source/depth/length metadata; Wasmi and Wasmtime rehome these views into caller storage before temporary cleanup. Binary package mappings for custom enum branches and untyped raw Wasm conventions remain gated. |
| Package distribution and reproducibility | First local slice complete | `memobits.lock` v1 records exact local identities, selected exports, edge-local bundled/sidecar policy, source input hashes and binary artifact hashes. `mb lock` refreshes atomically; `mb lock --check` verifies without writing; build/check/source run/test validate an existing lock, and `--locked` requires one. Remote fetching, registries, ranges and signatures remain deferred. See the [package dependency design](design/package-dependencies.md). |
| Language Server Protocol (LSP) — S5-4 | 10–20 days for a bounded initial version | A stdio JSON-RPC server now discovers one or more workspace roots, publishes syntax and in-memory semantic diagnostics, includes newly opened source modules in workspace resolution, follows same-module and direct/grouped/module-only imports plus visible function, closure, match-arm and expression-block declarations, filters completion to current/imported modules plus visible locals, applies full or ranged document changes, and supports cancellable asynchronous definition/completion requests. See [LSP design](design/lsp.md). |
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
