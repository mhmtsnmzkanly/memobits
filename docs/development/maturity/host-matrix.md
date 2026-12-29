# Host and export boundaries

This matrix describes the current checkout. Each row is a distinct boundary.
A supported private Core value does not automatically become a portable
Component value or a browser service argument. The [compatibility
contract](../../compatibility.md) and [Component contract](../../language/component-model-contract.md)
define the actual promises. The [ABI assessment](../abi-web-candidates.md)
remains a proposal.

## Values

Yes means the boundary has support for the listed family. Partial means the
listed restrictions apply. Deliberate means the boundary does not expose
that family directly. Research means no general contract is established.

The two Core engines share the entry decoder. Here Core entry means a
zero-argument application entry invoked by `mb run`, not an arbitrary
package export. A package library has separately selected exports and a
linking contract. The typed session SDK retains an owned state and invokes
selected exports. Neither exposes the service transport as a general value
serializer.

| Family | Wasmi standalone / Wasmtime Core entry | Wasmtime Component | Typed state session |
| --- | --- | --- | --- |
| Bool, char | Yes, validated scalar | Yes, canonical scalar | Deliberate, scalar projection API is narrower |
| Integer | Yes, signed and unsigned widths | Yes, width and signedness | Partial, i32/u32 arguments and queries |
| Float | Yes, f32/f64 | Yes, canonical float | Partial, finite f32/f64 arguments; guest queries can return nonfinite values |
| String | Yes, owned UTF-8 | Yes, canonical string | Partial, retained in state; no generic string argument |
| Bytes | Partial, List<u8> within supported entry shapes | Yes, list<u8> | Partial, numeric list copies via list session |
| Option | Partial, scalar option and nested option families | Partial, scalar options through 32 levels; borrowed String result exceptions | Deliberate, no generic option projection |
| Outcome | Partial, supported T ! E and T ?! E metadata | Partial, supported scalar success and Error records | Deliberate, no generic outcome projection |
| Record | Partial, supported aggregate entry layout | Partial, public nonempty non-generic records with supported fields | Partial, retain records and query through named scalar/list exports |
| Enum | Partial, supported unit and payload variants in aggregates | Partial, supported unit or single-payload variants with compatible shapes | Deliberate, no generic variant transfer |
| List | Partial, supported element layouts and bounded result decoding | Partial, primitive, String or public row leaves through 16 levels | Partial, numeric u8/u32/f64 list copies and retained nested lists |
| Fixed array | Partial, supported aggregate layout | Partial, nonempty fixed arrays map to tuples | Partial, fillInto copies u8/u32/f64 arrays through a matching export |
| Nested aggregates | Partial, entry layout and decoding budgets apply | Partial, each nested field must satisfy the adapter rules | Partial, remain in Wasm; project through exported operations |

| Boundary | Transport and authority |
| --- | --- |
| Native event host | Partial, typed services use bounded scalar arguments and byte/text buffers, status and events |
| Browser page | Partial, same service wire, host policy controls grants and resources |
| Browser Worker | Partial, broker copies bounded buffers and delivers events to Worker |
| Typed session page / Worker | Partial, same trusted SDK operations in either context, explicit close and ownership checks |

The [Core decoder](../../../crates/memobits-runtime/src/entry.rs) and
[entry value types](../../../crates/memobits-runtime/src/lib.rs) show the
actual decoded families. Aggregate results have a 65,536-unit budget and
depth limit 24. The [Component contract](../../language/component-model-contract.md)
lists exact type and direction restrictions. The [backend tests](../../../crates/memobits-wasm/tests/)
and [Component integration tests](../../../crates/memobits-cli/tests/cli_cases/components.rs)
exercise lowering and refusals. The [platform facade](../../../crates/memobits-runner/web/platform/web.md)
describes operation IDs, status and events. The [session contract](../../../crates/memobits-runner/web/state-session.md)
and [list contract](../../../crates/memobits-runner/web/list-session.md)
describe the retained state and projection restrictions.

Core package exports and Component exports have different shape rules.
Core package records and enums require valid metadata paths and reject
recursive by-value shapes. Nonempty fixed arrays are checked by element
shape without expanding each element. Record fields can use Core row lists;
array elements and enum payload lists use the component list predicate.
Component records and variants have narrower field and payload rules.
Direction-specific lowering and ownership checks remain in the compiler and
adapters. These predicates do not certify a foreign allocator or authorize
arbitrary raw pointers.

The [shared traversal](../../../crates/memobits-wasm/src/abi_support.rs)
replaces repeated record, enum and array field dispatch. The edge policy
preserves the distinct list rules and borrowed String Option shortcuts.
The Component predicates remain separate because canonical flattening has
additional constraints. The traversal tracks active nominal types and removes
them on return, so repeated sibling types remain valid. Its tests cover
cycles, empty and large arrays, invalid list leaves and the 16/17 depth
boundary. The package codec, entry metadata and actual lowering still
validate their own contracts.

## Operations and authority

| Boundary | Operations | Denial and lifecycle |
| --- | --- | --- |
| Native event host | Partial, platform-supported filesystem, network and other services | Explicit grants before effects; host owns resources and event queues |
| Browser page | Partial, UI, Canvas, network, storage and supported platform services | Trusted terminating guest only; host policy controls grants, named endpoints and keys; close releases resources |
| Browser Worker | Partial, same brokered services; DOM and browser policy enforced on page | Worker cancellation and broker cleanup; late events can arrive; committed writes cannot be undone |
| Typed session | Partial, trusted package instance, start/load/step/update/query/queryInto/fillInto/close | Exclusive ownership transitions and explicit close; reject wrong signatures and invalid sizes |
| General JS execution | Deliberate, unavailable | No arbitrary eval, raw HTML or unrestricted host access |
| General GPU and browser support | Research, capability-specific adapters exist | Hardware, permissions and browser support vary; no portable universal guarantee |

See the [Web host](../../../crates/memobits-runner/web/README.md),
[typed facade](../../../crates/memobits-runner/web/platform/web.md),
[UI policy](../../../crates/memobits-runner/web/platform/ui.md),
[graphics](../../../crates/memobits-runner/web/platform/graphics.md),
[typed state](../../../crates/memobits-runner/web/state-session.md) and
[retained numeric lists](../../../crates/memobits-runner/web/list-session.md)
for exact operations and limits. Browser storage is origin scoped. Browser
network requests remain subject to browser policy and CORS.

### Operations by execution environment

Yes applies only to the named operation and its contract. Partial requires
the restrictions in the last column. No means the interface deliberately
does not provide the operation. The references below describe the tested
fixtures, not a guarantee for every artifact or browser.

| Environment | Operation | Support | Boundary and evidence |
| --- | --- | --- | --- |
| Wasmi standalone | Run Core application and decode entry | Yes | [Embedded hosts](../../compiler/embedded-hosts.md), bounded decoder above |
| Wasmi standalone | Run Component | No | Component uses Wasmtime |
| Wasmtime Core | Run Core application and decode entry | Yes | [Embedded hosts](../../compiler/embedded-hosts.md) compares identical bytes with Wasmi |
| Wasmtime Core | Run Component | No | Select Component execution separately |
| Wasmtime Component | Invoke Component export | Partial | [Component contract](../../language/component-model-contract.md) limits shapes and directions |
| Native platform / CLI | Console, clocks, random, arguments | Partial | [CLI](../../../crates/memobits-cli/README.md) grants and startup requests apply |
| Native platform / CLI | File, environment and network operations | Partial | [Platform examples](../../../crates/memobits-runner/platform/README.md) and CLI require explicit policy; individual resources are scoped |
| Native platform / CLI | DOM and browser graphics | No | Browser services require a browser host |
| Browser page | DOM and styles | Partial | [UI](../../../crates/memobits-runner/web/platform/ui.md) creates constrained elements and properties under host policy |
| Browser page | Canvas 2D | Partial | [Graphics](../../../crates/memobits-runner/web/platform/graphics.md) limits handles, dimensions and operations |
| Browser page | GPU | Partial | [GPU](../../../crates/memobits-runner/web/platform/gpu.md) uses policy-selected programs and device support |
| Browser page | Fetch and storage | Partial | [Typed facade](../../../crates/memobits-runner/web/platform/web.md) uses permitted endpoints and keys; CORS, quota and asynchronous completion apply |
| Browser Worker | UI, graphics, fetch and storage | Partial | [Platform broker](../../../crates/memobits-runner/web/platform/broker.mjs) mediates effects on the page; Worker has no direct DOM access |
| Browser Worker | Arbitrary JS execution | No | No unrestricted evaluation through the guest interface |
| Typed state session | Retain, move, update and query state | Partial | [State contract](../../../crates/memobits-runner/web/state-session.md) requires trusted import-free libraries and matching signatures |
| Typed state session | Save/load and reusable projections | Partial | Same contract, numeric transfers only, bounded by maxBytes; guest defines save format |
| Typed state session | Generic state serialization | No | No raw memory or generic field projection |

## Evidence

- [Wasm backend tests](../../../crates/memobits-wasm/tests/) cover execution,
  aggregate layouts, calls, nesting, traps and bounded generated cases.
- [Component contract](../../language/component-model-contract.md) describes
  canonical input copies, post-return cleanup and unsupported shapes.
- [Embedded host verification](../../compiler/embedded-hosts.md) describes
  same-artifact engine comparisons and native event behavior.
- [Web verification](../../../crates/memobits-runner/web/README.md) and
  [platform checks](../../../crates/memobits-runner/web/platform/verify.cjs)
  exercise browser services and refusals. Session checks include
  [direct](../../../crates/memobits-runner/web/state-session-test.mjs) and
  [Worker](../../../crates/memobits-runner/web/worker-session.mjs) implementations,
  including [Worker lifecycle checks](../../../crates/memobits-runner/web/worker-lifecycle.cjs).
- The [two-direction rehearsal](../../../benchmarks/development/verify/README.md#compatibility-rehearsal)
  and [verification runner](../../../benchmarks/development/verify/run.py)
  compare the same artifacts with previous and current readers. Run with
  `--compat` and the documented `--previous-*` options. This evidence applies
  to the tested fixtures and tool profiles.
