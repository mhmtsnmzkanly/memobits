# Component Model interface contract

Application components support scalar/Unit results, owned strings, supported
lists, public records, enums, tuples, fixed arrays and primitive `T?` through
thirty-two nested levels, and `T ! Error` / `T ?! Error` for bool, char,
integer or float `T` with root or supported derived `Error`. Library
Components support the bounded signatures listed below. This is not the
complete Component Model contract. Recognized
compiler-generated checked traps and stack exhaustion use
the faulting core module's trap metadata and instruction; ambiguous or nested
component traps retain the generic engine diagnostic. The
[engine decision](rules.md#13-execution-traps-and-the-host)
selects WIT and the overall type mappings. The limits below describe shipped
behavior; they do not define a stable external ABI.

## Application result limits

The native runners decode aggregate results to a common value tree. The
budget is 65,536 units per result, counting each node and each UTF-8 byte of
text, field names and case names. Maximum child depth is 24. The Component
runner applies this check after canonical lifting and post-return. The Core
runner checks offsets and active tags before copying. The Core layout
description is capped at 64 KiB. A fixed array maps to a WIT tuple, as does
a positional tuple. For example, `(42, true)` returns
`tuple([i32(42), bool(true)])`. Option and outcome entries use their own
contracts below.

## Current boundary

`mb build` wraps the emitted Core module in a Component.
`mb build --core` publishes the module directly. Application `main` is a zero-argument export;
library functions use manifest `[exports]` aliases. A
primitive application option or outcome, including one-to-thirty-two-level nested scalar options,
uses a private entry adapter and metadata. Direct WIT `string`, lists, public
records, enums and fixed arrays use canonical adapters within the limits below.
Those adapters copy values across the boundary and clean owned values through
canonical `post-return`. The private format is not a WIT
or canonical ABI contract: a Component Model boundary needs its own validated
adapter, rather than treating the private entry result as a canonical result.
See [artifact output](../compiler/architecture.md#artifact-output) and [outcome implementation](../compiler/architecture.md#runtime-engines-and-entry-adapters).

## WIT type mapping and boundaries

The accepted directions apply to fully instantiated, externally representable
values. The table records the current mapping target and shipped boundary.

| Memobits source type | WIT target | Current bounded support |
| --- | --- | --- |
| `bool`, `char` | `bool`, `char` | Scalar values; reject invalid Unicode scalar values at a boundary. |
| `u8`–`u64`, `i8`–`i64` | `u8`–`u64`, `s8`–`s64` | Preserve width and signedness, including narrow integer validation. |
| `f32`, `f64` | `f32`, `f64` | Preserve the Component Model's floating-point semantics. Do not promise NaN payload identity without a separate contract. |
| Unit function result | No WIT result | Supported for application and library results. Unit parameters and Unit stored as aggregate fields remain gated. Outcome Unit success maps to `result<_, error>`. |
| `string` | `string` | Supported for direct application results and library parameters/results, and as the element of nested lists through depth sixteen. Wasmtime's canonical UTF-8 lowering validates host strings; adapters copy inputs into owned Memobits strings, release canonical input buffers after the call, and release returned allocations through `post-return`. A borrowed String parameter is also supported when it is the declared source of a library `(borrow string)?` result; the result view is copied to owned WIT storage before return. A public record result may contain exactly one such borrowed String Option field, including nested Option chains; fixed arrays may contain multiple borrowed Options. The adapter copies each present view into canonical owned storage and releases it in `post-return`. Nesting beyond sixteen list levels remains gated. |
| `List<T>` | `list<T>` | Supported for primitive scalar, string and public row leaves through sixteen nested list levels. See [aggregate adapters](#aggregate-adapters) for row limits. Inputs use recursive guest-owned copies and release canonical allocations after transfer; results use recursive canonical post-return cleanup. Nesting beyond sixteen levels and other owned element types remain gated. |
| `T?` | `option<T>` | Application results with one through thirty-two nested scalar options map to the same depth of WIT `option`, preserving every `Some`/`None` state. Library exports support primitive options with owned scalar parameters, plus the borrowed String result shapes described for `string`. Untyped raw Wasm conventions remain gated. Internal tags and payloads are converted to the canonical ABI. |
| `T ! E`, `T ?! E` | `result<T, E>`, `result<option<T>, E>` | Application results and explicitly exported library results support Unit or bool, char, integer or float `T` and root or derived `Error` records whose fields are public primitive scalars, supported unit or primitive-payload enums, `String`, recursive Lists with primitive or String leaves through sixteen levels, recursively nested public records, or fixed arrays with primitive/String leaves; Unit maps to `result<_, error>`. Derived error records preserve declared fields and full type identity. String leaves transfer their UTF-8 pointer/length to canonical WIT storage; primitive Lists transfer pointer/length and release their guest allocation; Recursive List fields are rebuilt as canonical descriptors and their nested String and List allocations are released recursively in `post-return`. Unsupported/private or other aggregate fields remain gated. Returned `Err` is not a trap. |
| Tuple | `tuple<...>` | Preserve element order. Source tuple labels do not create WIT fields. |
| Public nominal struct | Named WIT `record` | Shipped for non-empty, non-generic records with all fields public and primitive, `String`, List fields with primitive, string or public row leaves through 16 levels, or nested public non-generic records. Nested WIT records preserve each nominal type. Flattened canonical fields are copied into inline guest record layouts; normalized field-name collisions, private nested types and unsupported shapes are rejected. Core inputs are copied into guest-owned storage and released after the call; canonical String/List inputs are released after transfer. Core results are copied to 8-byte-aligned canonical storage; nested String/List allocations and the result block are released by `post-return`. Other owned fields and structural anonymous records remain gated. |
| Public nominal enum | WIT `enum` or `variant` | Shipped for non-generic enums whose cases are unit-only, carry at most one primitive payload each with a shared canonical flat type, carry String payloads, carry recursive primitive/String List payloads through sixteen list levels (List cases share one WIT List type), or carry one public record payload type with the record adapter's supported primitive, String, List and nested-record fields. Preserve case order and normalized names. Convert case indices and payloads between canonical flattening and compact guest tags/aligned payload storage. String, List and record inputs are copied to guest-owned storage and canonical buffers are released after transfer; String, List and record results use canonical indirect-result memory and release owned payloads and the result block in `post-return`. Other owned and multi-field payload cases remain gated. |
| `array<T, N>` | Fixed-length nested `tuple<...>` | Direct parameters and results support non-empty arrays of primitive, String, supported List, primitive-payload, String-payload, supported List-payload or supported public record-payload enum, and public non-generic record elements with the record adapter's supported fields, including recursively nested arrays of these values. Emit a WIT tuple with exactly `N` elements at each level; never lower to variable-length `list<T>`. Canonical input/output follows the record adapter's flattening and indirect-result rules. String/List inputs are copied into guest-owned storage and canonical inputs are released after transfer; returned values are released by `post-return`. Unit elements and zero-length arrays remain gated. |
| `Box<T>`, recursive types, functions/closures, `borrow`/`share` values | Unresolved | Gate at the boundary. WIT resources are not automatically equivalent to Memobits `Box` or lexical loans. |

`T ?! E` is a result whose success is optional; `Ok(None)` and `Err` stay
distinct. Generic declarations are not exported as polymorphic WIT functions:
only a supported concrete instantiation can be considered, after an explicit
export and naming rule exists. Unsupported type combinations must fail with a
source-located diagnostic; do not emit a lossy interface or fall back to the
private core ABI.

## World and exports

The default build exports the configured application entry as `main`.
The generated WIT describes a plain function. The CLI profile imports
only services the program uses. For the [scalar example](../../examples/topics/component/README.md)
the sibling WIT contains the following world.

```wit
package root:component;

world root {
    export main: func() -> s32;
}
```

The shipped application Component supports zero-argument entries with scalar,
Unit, primitive `T?`, scalar options through thirty-two levels, and supported
`T ! Error` / `T ?! Error` results. A component validator and independent WIT
decoder check the actual export and type; `mb run` invokes supported
Components for comparison with core Wasm.
Source runs and tests default to Wasmi. Components run with Wasmtime. A
component without a supported `main`, with a wrong signature, or supplied to
an unsupported command must produce a clear error before guest execution.

For libraries, the manifest export table selects functions; public visibility
alone does not add exports. Supported library signatures include owned scalar
parameters and scalar or Unit results, primitive options and outcomes, direct
String/List/record/enum/array shapes, and the borrowed String Option results
described in the table above. The optional payload and outcome success payload
must be bool, char, integer or float; outcomes support root `Error` and
supported derived errors while preserving public fields and concrete identity.
Deterministic WIT names and ordering apply. A host can call parameterized
exports with up to 16 flattened canonical parameters; larger flat signatures
are rejected. `mb run` invokes supported zero-argument exports; parameterized
library exports are called by an external Component host.
Type exports and unsupported signatures remain gated. Application and library selection, export aliases, visibility,
and failure atomicity must continue to follow the existing artifact contract.
The flat-parameter boundary is tested at both edges: a 16-parameter library
export builds, exposes ordered kebab-case WIT parameters, and can be called
through the Component API; a 17-parameter export is rejected without replacing
an existing output artifact.
The decoded world and package names describe the generated interface.
The package identity comes from the artifact header. A Component build
publishes a sibling [WIT document and JSON locator](artifact-header.md#generated-wit).
Core builds omit the WIT file.

## Names and collisions

The proposed deterministic normalization for generated WIT identifiers is:

1. Accept ASCII letters, digits, `_` and `-`; reject other characters with a
   diagnostic at the originating declaration. Do not transliterate Unicode.
2. Split on underscores and hyphens, lowercase-to-uppercase transitions, and
   before the final capital in an uppercase run followed by lowercase (so
   `HTTPServer`, `http_server` and `http-server` all become `http-server`).
   Lowercase ASCII letters and join non-empty words with one hyphen. Digits
   remain within their word; because WIT kebab-case requires every hyphenated
   segment to start with a letter, reject names such as `value_0` rather than
   emitting `value-0` and relying on component validation to fail later.
   Reject an empty result or a result whose first character is not a letter.
3. Escape a WIT keyword with `%` in WIT source without changing its external
   name. Validate the result against the pinned WIT parser and Component Model
   name rules; reject anything those rules disallow.

Reject collisions after normalization and WIT name equivalence, including
collisions between distinct source identifiers and between exported types or
functions; report both source declarations. Never silently append
order-dependent suffixes or discard an export. Apply the same policy to fields,
cases and parameters in their respective WIT namespaces. Manifest export
aliases are normalized by the same algorithm. WIT package naming and long-term
compatibility are separate from the loader's current opaque package value and
remain S5-3 decisions.
Tests cover the 16-parameter canonical flat limit and reject the 17-parameter
case before output replacement. They also verify that aliases and parameters
which normalize to a non-letter kebab-case segment are rejected before output,
with source diagnostics and an existing artifact preserved.
Normalized parameter collisions, the reserved outcome `types` export name,
repeat-build byte stability, and a forged outcome marker that disagrees with
the actual WIT result are also covered by rejection or determinism tests.

## Canonical ABI and ownership

The component's visible interface is WIT; the lowered core signatures, memory,
string encoding, allocation and cleanup must follow the Component Model
[Canonical ABI](https://github.com/WebAssembly/component-model/blob/main/design/mvp/CanonicalABI.md)
for the chosen toolchain/profile. Internal Memobits layout is an implementation
detail and must not be exposed as canonical layout without a proven adapter.

For owned values crossing the boundary, specify and test which side owns each
allocation at each transition. For lists and strings the implementation must
provide the required memory and reallocation operations and arrange post-return
cleanup where the selected canonical lift requires it. Prove no leaks, double
frees, invalid UTF-8 acceptance, use-after-free or unbounded same-instance
heap growth on successful calls and normal error returns. Define allocation
failure and traps separately: a trap is not an `Err`, and a trapped instance
must not be resumed under the current CLI lifecycle. Do not translate lexical
`borrow` or `share` to component resource handles without a separate lifetime,
identity, mutation and reentrancy contract.

For application and library outcome boundaries, Unit, bool, char, integer or float
successes and the built-in root `Error` or a supported derived error are accepted for both result forms.
Library functions can also take owned scalar parameters. The optional form
preserves `Ok(Some(value))`, `Ok(None)` and `Err(error)`. Unit success is represented as WIT `result<_, error>` and renders as `Ok(unit)`. The root error is exposed in the `types` interface as a named `error` record
with one `code: u32` field. The WIT result is `result<T, error>` or
`result<option<T>, error>` for supported primitive `T`. The adapter checks the private concrete identity before removing
that internal word and presenting the error record; it rejects a mismatched
identity. Entry metadata readers accept version 12 only. It records option depth,
enum cases and payload layouts, leaf paths, List element types, and nested
error field offsets. Derived errors retain their declared identity in the
`types` interface. The adapter copies each supported field to its canonical
offset. Owned strings and nested Lists need cleanup after lifting. Repeated
calls repopulate the return cell. Private fields and unsupported shapes
prevent export.

## Aggregate adapters

Owned lists of public records use a separate recursive adapter. A row may
contain scalar values, strings, other public records and lists of those
types. Each record must be nonempty, non-generic and public with public
fields. Cycles, more than 32 active row levels, private collection types,
arrays and enum fields in rows are rejected. Each list chain is limited
to 16 levels. The existing restrictions on mixed signatures and borrowed
parameters still apply.

The [row adapter](../../crates/memobits-cli/src/component/rows.rs) converts
canonical pointer-length pairs and guest three-word descriptors using
their respective strides and offsets. It releases canonical inputs during
lowering, guest result allocations during lifting, and lifted copies at
`post-return`. These copies require extra space while both layouts are live.
The [fixture](../../benchmarks/row-transfer/src/main.mb) includes UTF-8,
an aligned f64, a list of records and a list of strings in the same row.

Direct `List<T>` parameters and results also map to WIT `list<T>` when
`T` is a primitive scalar or `String`, through sixteen nested list levels. The
recursive adapter copies canonical inputs into owned Memobits List storage,
including separate allocations for string bytes and nested list data, transfers
that owner to the guest, and releases canonical input buffers at every nested
level after the call. For returned lists, canonical `post-return` recursively
releases owned String allocations and canonical list buffers at every nested
level. Nesting beyond sixteen levels and other owned element types remain
gated. This adapter uses the same guest allocation and release exports as the
direct String adapter.

Public nominal records map to WIT `record` when they have at least one field,
are non-generic, and every field is public and has a supported primitive,
String, List, or nested public record shape, within the limits in the table. The adapter preserves the nominal type identity,
checks normalized field-name collisions, and copies
flattened canonical fields into guest-owned core storage. It releases each
parameter block after the guest call; multi-field results use canonical
indirect-result storage and release the temporary guest result in the call or
the canonical result block during `post-return`. String fields use the canonical
UTF-8 allocator, List fields use canonical list allocation, and returned
String/List allocations, including recursively nested lists and their String
leaves, are released by `post-return`. Nested public, non-generic records use
their own nominal WIT record types and flatten recursively for canonical
parameters and results. Fixed arrays of supported values are also accepted; Unit fields and other
unsupported owned values remain gated.

Public nominal unit-only enums map to WIT `enum`. Supported single-payload enums
map to WIT `variant`, including the owned cases in the mapping table. Canonical case indices and
payloads convert to and from the guest enum's compact tag and aligned payload
storage. The adapter releases parameter allocations after the call. Indirect
canonical results use temporary guest storage released by `post-return` after
the host consumes the value. Other owned cases and multi-field payloads remain gated.

## Host imports v1

The builder imports only reachable members of the
[WIT package](../../crates/memobits-host/wit/host.wit) `memobits:host@1.0.0`.
The runner checks the exact interface version, member, parameter and result types and
startup grant before instantiation. Unversioned interfaces are rejected.
Unknown versions fail even when only the patch number differs.

| Interface | Operations in addition to the grant query |
| --- | --- |
| console | Text and byte streams, line and scalar reads, flush and terminal checks |
| args | Count and read arguments |
| env, fs-read | Read a named environment value or input snapshot |
| fs-write | Create, delete, move or rename a granted file |
| wall, monotonic, random | Unix milliseconds, elapsed nanoseconds and a random u32 respectively |
| http | Start, poll, read a body and close a request through an embedding transport |
| custom | Registered numeric functions with up to 16 parameters and one numeric or Unit result |

The [host adapter](../../crates/memobits-cli/src/component/hosts.rs) lowers
strings and byte lists against guest memory. Text inputs use a length lookup
followed by a copy. Missing values have negative length. The pending console
line is scoped to the invocation. The guest supplies the destination and
capacity for each transfer. Canonical return descriptors use the reserved
prefix of linear memory. Sized console reads accept up to 16 MiB per call.
When a Component uses host text or buffers, its outcome adapter reads the
same imported memory as the guest. Modules without those imports use
their own memory.
Scalar reads preserve CR and LF and use `0x110000` for EOF.

Callback members use `call-x` followed by the lowercase hexadecimal bytes
of their exact registration name. The runner checks the registry and
signature before instantiation. Guest wrappers check optional grants.
Denied raw calls trap before invoking the provider.

### WASI comparison

WIT describes the interface. A WASI 0.2.2 host would still need an adapter.

- [CLI arguments and environment](https://raw.githubusercontent.com/WebAssembly/wasi-cli/v0.2.2/wit/environment.wit)
  use lists. Filter names before exposing a snapshot. [Standard streams](https://raw.githubusercontent.com/WebAssembly/wasi-cli/v0.2.2/wit/stdio.wit)
  use resources and require UTF-8 decoding for scalar reads.
- Convert [wall time](https://raw.githubusercontent.com/WebAssembly/wasi-clocks/v0.2.2/wit/wall-clock.wit)
  to checked milliseconds and subtract a launch reading from the
  [monotonic clock](https://raw.githubusercontent.com/WebAssembly/wasi-clocks/v0.2.2/wit/monotonic-clock.wit).
  Adapt [random bytes](https://raw.githubusercontent.com/WebAssembly/wasi-random/v0.2.2/wit/random.wit)
  to one u32 per call.
- [Preopened directories](https://raw.githubusercontent.com/WebAssembly/wasi-filesystem/v0.2.2/wit/preopens.wit)
  need explicit file mappings. The [outgoing HTTP handler](https://raw.githubusercontent.com/WebAssembly/wasi-http/v0.2.2/wit/handler.wit)
  needs destination checks and a resource table for polling and cancellation.

The [WIT specification](https://github.com/WebAssembly/component-model/blob/main/design/mvp/WIT.md)
defines worlds, functions, names and value types. WIT and the Component Model
continue to evolve: pin a mutually compatible version in the implementation
and do not assume later proposal features, such as fixed-length lists, are
available in the selected baseline.

## Linking local packages

A Component embeds the selected Core library modules, including the resolved
closure of external packages. The resulting file needs no package directory.
The linker checks each module identity, header, selected export and import,
rejects cycles and package start functions, and validates the completed
Component before publication. A required library service must be required
by the root. An optional service needs a root request. The runner still
checks the grant at startup.

[Dependency memory](package-dependencies.md#dependency-memory) applies to
each importer. Internal source compiles into that module. For isolated
instances, scalar arguments and results pass directly. An owned string,
list, fixed array, record or enum in the package ABI selects a generated
adapter. A private function table connects it once both instances exist.
Only the adapter imports both memories. This needs Core multi-memory support
in the Component engine.

The adapter validates ranges, allocation headers, UTF-8 and enum tags,
copies live elements and active fields into the receiving heap, and
releases moved allocations. The receiving module owns the new data.
Results travel in reverse. Successful calls release temporary cells.
Invalid descriptors and allocation failure trap. Discard a trapped instance.
See the [fixed heap regressions](../../crates/memobits-cli/tests/fixed_memory_packages.rs)
for repeated transfers, nested lists and invalid results.

Isolated Component calls reject reference parameters and borrowed results
before publication. Use internal source or a supported Core package call
for those signatures. The outer WIT export contract is independent.

### Dense row transport

Component list adapters use a bulk copy for rows whose recursive field
layouts agree at every offset, with no gaps, tail padding or owned
descriptors. Other rows retain field conversion and recursive post-return
cleanup. The fast path still copies bytes between independently owned
buffers. It preserves all previous shape limits and wire formats.

Run `cargo test --locked -p memobits-cli --test cli row_lists` for empty,
dense, padded and nested owned round trips on a two-page fixed heap.

The [dense row comparison](../../benchmarks/dense-rows/README.md) measures
the embedded Wasm adapter separately from host lifting and lowering.
