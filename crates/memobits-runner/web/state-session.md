# Typed state in a trusted Core instance

[The session SDK](list-session.mjs) can retain an exported Memobits record or
nested list between calls. Its fields and nested allocations stay in Wasm.
Use this when the application owns a model with several fields, when a
mutating operation needs exclusive access, or when the UI only needs a
projection. For direct array reads and replacement of a single flat numeric
list, use [openListSession](list-session.md).

## Example

The [station library](../../../benchmarks/record-session/src/main.mb) keeps
the clock and a title in a nested record. Each row owns a list of counters.
The host supplies trusted library bytes. No numeric field offsets or Wasm
pointers appear in the application.

```js
import {openStateSession} from "./list-session.mjs";

export async function run(bytes) {
    const options = {dispose: "dispose"};
    const stations = await openStateSession(bytes, options);
    let save;
    try {
        stations.start("start", 512);
        stations.step("step", 3);
        const tick = stations.update("update", 2); // 2
        const visible = new Uint32Array(16);
        const count = stations.queryInto(visible, "preview", visible.length);
        if (tick !== 2 || count !== 16 || visible[0] !== 5) throw Error("Unexpected state");
        save = stations.query("save");
    } finally {
        stations.close();
    }

    const restored = await openStateSession(bytes, options);
    try {
        restored.load("load", save);
        return restored.query("peek", 1); // 6
    } finally {
        restored.close();
    }
}
```

The same library has a priced inventory with an eight-byte aligned f64 and a
`List<string>`. Open it with `{dispose: "close_inventory"}`, then use
`start("inventory", 2.5)`, `update("restock", 6)` and `query("value")`.
The result is 15. A separate owner uses `nested_dispose` for a root
`List<List<u32>>`.

## Ownership contract

The required `dispose` option names an export taking exactly one owned
state and returning unit or a supported scalar. Its parameter defines the
session's type. Record identity includes both the declaring module and the
type name. The adapter checks inline sizes, alignment and field offsets in
the v12 package metadata before reserving two disjoint storage cells.
Field values are never decoded by the host.

| Method | Matching guest contract | Effect |
| --- | --- | --- |
| `start(name, ...scalars)` | Scalars → owned state | Initialize once |
| `load(name, words, ...scalars)` | Scalars then an owned numeric list → owned state | Initialize a fresh session from one copied typed array |
| `step(name, ...scalars)` | Scalars then owned state → same owned type | Move the old owner into the call and swap to the result cell |
| `update(name, ...scalars)` | Scalars then `share` state → unit or scalar | Mutate the same cell exclusively during this call |
| `query(name, ...scalars)` | Scalars then `borrow` state → scalar or owned numeric list | Return a number or a private copy and release temporary guest storage |
| `queryInto(dest, name, ...scalars)` | Same borrow with a numeric list result | Fill a matching reusable destination and return the count |
| `fillInto(dest, name, ...scalars)` | Scalars, `borrow` state, `share array<T, N>` → u32 | Copy the reported prefix from a reusable guest array |
| `close()` | Configured consuming export | Drop a live state once, free scratch storage and retire the instance |

The guest defines its save format. In the example, the first word stores
the tick and subsequent words hold mutable counters. The decoder restores
the title and second counters. Applications should validate their own
versions and invariants before trusting saved data. Load into a fresh
session, verify it and then close the old session. Serialized data never
contains allocator headers or references to the first instance.

Preflight errors leave the current owner intact. An undersized destination
stays unchanged and the temporary result is released. A trap or invalid
guest result discards the instance without retrying a move or destructor.
Close is idempotent. The same-instance `share` behavior is specific to this
adapter. [Cross-package calls](../../../docs/language/package-dependencies.md#calls-across-isolated-memories)
use separate memories and their existing copy rules.

## Scope and limits

- Use trusted, terminating, import-free Core libraries. The metadata is a
  contract with a known compiler, not a means of authenticating untrusted
  code. The adapter adds no imports or new language rules. For untrusted
  entry programs see [isolated execution](README.md#isolated-execution).
- Supported state includes nonempty nominal records with primitive fields,
  owned strings, nested records, supported fixed arrays and lists with
  primitive or string leaves up to sixteen list levels. Inline enum fields,
  boxes, arbitrary generic collections and borrowed results are outside
  this adapter. The compiler also limits which library signatures may be
  exported. Public rows can own further records and lists, including
  labels and nested shipment lots. A list of these rows can be a root
  or a field. Use the private session build below for Queue and IntMap.
- The JS boundary accepts i32, u32, f32 and f64 scalars. Numeric lists for
  save, load and projections use u8, u32 or f64. The same private buffer
  rules as [list sessions](list-session.md) apply. There is no raw state
  snapshot. A short query result leaves the destination tail untouched.
- `maxBytes` bounds each numeric transfer, up to 256 MiB. It does not cap
  allocations inside the guest. `stats()` exposes current Wasm pages,
  calls and copied list bytes read and written. This excludes scalar
  arguments, descriptors, internal storage, UI work and Worker messages.

## Private collection owners

Use `--session` when a trusted library needs a private, persistent data
structure with no binary package consumers. The [port](../../../benchmarks/port-session/src/main.mb)
keeps a Queue of owned cargo labels and an IntMap of totals in one
`Port` record. Each call operates on the same guest allocations.

```js
const port = await openStateSession(bytes, {dispose: "dispose"});
try {
    port.start("start");
    port.update("enqueue", 3, 42);
    port.update("unload");
    if (port.query("total", 3) !== 42) throw Error("Lost cargo");
    port.step("reset");
} finally {
    port.close();
}
```

The [session section](../../../docs/language/artifact-header.md#instance-local-owners)
contains no portable field schema. The SDK validates owner ID, size,
alignment and access for each call. The guest remains responsible for
moving and dropping the entire owner. No JS method can read a Queue or
IntMap backing store. Closing or terminating the instance discards this
state. For persistence across reloads, provide explicit save/load methods.
Session owners use the same trusted execution and transfer limits as
package records. A malformed or hostile module is outside this contract.

## Row ownership and reusable projections

The shipment fixture retains `Manifest.rows: List<Shipment>` between
calls. Open with `dispose: "close_manifest"`, call `start("manifest")`
and then `update("dispatch", 7)`. The guest moves seven labelled shipments
from a local FIFO into the manifest and returns the first port's total
(3) from a local IntMap. Each batch releases the queue and map.
`query("cargo_count")` reports the accumulated number of rows.
With `dispose: "close_shipments"`, `start("shipments")` retains the
list directly and `query("received")` returns 42. No row handles escape.

When the UI needs at most 16 counters, replace the variable-size projection
in the station example with a fixed-capacity export.

```js
const visible = new Uint32Array(16);
// Dynamic result, one guest list per preview.
stations.queryInto(visible, "preview", 16);
// Fixed result, reuse both buffers after the first call.
const used = stations.fillInto(visible, "fill", 0);
```

The last argument is the starting row. The host accepts fixed arrays of
u8, u32 or f64. Their full capacity must fit the matching private destination
and `maxBytes`. A single disjoint guest allocation grows on demand. It is
zeroed before every call and released at close. An invalid returned count
retires the instance without copying data. Only the first `used` values
change in JS. `stats().projectionAllocations` counts adapter reservations
for this array, excluding allocations made inside guest code.

## Reproduce

From the repository root with the release CLI, Node 20+, Playwright and
Chromium installed, run these commands in order.

```sh
cargo build --locked --release -p memobits-cli --bin mb
p=benchmarks/record-session/project.toml
target/release/mb test --project "$p"
target/release/mb build --project "$p" --lib --core --strip --output target/record.wasm
node crates/memobits-runner/web/state-session-test.mjs target/record.wasm
node benchmarks/record-session.mjs target/record.wasm
```

The [benchmark](../../../benchmarks/record-session.mjs) runs identical
workloads in a page and a dedicated Worker. Each batch updates all 512
rows 512 times. Four warmups precede ten measured samples per mode with
alternating order. Checks cover every saved row and continuation in a
second instance. Timings exclude setup, save/load, messaging and drawing.


To repeat with a fixed two-page heap, copy the fixture into a temporary
directory and change only its allocator settings. The Node growth test
above requires the growable build.

```sh
tmp=$(mktemp -d)
cp -R benchmarks/record-session "$tmp/fixture"
sed -i 's/allocator = "growable"/allocator = "fixed"\nfixed_heap_pages = 2/' "$tmp/fixture/project.toml"
target/release/mb build --project "$tmp/fixture/project.toml" --lib --core --strip --output "$tmp/fixed.wasm"
node benchmarks/record-session.mjs "$tmp/fixed.wasm"
```

## Verify private and nested owners

Run after building `target/record.wasm` above. Use separate files for the
session, package and Component builds.

```sh
mb=target/release/mb
port=benchmarks/port-session/project.toml
rows=benchmarks/row-transfer/project.toml
"$mb" test --project "$port"
"$mb" test --project "$rows"
"$mb" build --lib --core --session --strip --project "$port" --output target/port.wasm
"$mb" build --lib --core --project "$rows" --output target/rows.wasm
"$mb" build --lib --project "$rows" --output target/rows-component.wasm
node crates/memobits-runner/web/port-session-test.mjs target/port.wasm
node benchmarks/record-session.mjs target/record.wasm target/port.wasm target/rows.wasm
```

The extended run checks FIFO, accumulated totals, reset with a live queued
item, a second instance and repeated moves of a nested shipment batch.
On Chromium 161.0.8219.4 both page and Worker completed 4,096 rounds,
49,153 port calls and 4,096 nested moves. Each fixed instance stayed at
19 pages including its two-page heap. The Node check also exhausts the
heap and verifies that a trapped session cannot be reused. These checks
are outside the timed counter batches.

## Reference measurement

Chromium 161.0.8219.4 ran one stripped artifact per memory policy in both
contexts. SHA-256 digests were `7ff5ba244f7abc42815954372ccf72f6070c3cc5fd01e13caa43f781d25d8396`
(growable) and `a75010925627991f0bf3d2b13e3588e1bd5fd51301e55f07bf8be5e0e112f703`
(fixed). Values are median milliseconds per batch on one machine.

| Work per step | Growable page | Growable Worker | Fixed page | Fixed Worker |
| --- | ---: | ---: | ---: | ---: |
| Owned move | 0.47 | 0.4175 | 0.47 | 0.425 |
| Exclusive update | 0.41 | 0.39 | 0.3975 | 0.4125 |
| Update and copy 512 counters | 2.1975 | 2.1625 | 2.195 | 2.1725 |
| Update and copy 16 counters | 0.95 | 0.8375 | 0.8575 | 0.815 |
| Reuse JS destination for 16 | 0.6625 | 0.7025 | 0.66 | 0.73 |
| Reuse both buffers for 16 | 0.635 | 0.59 | 0.595 | 0.5875 |

All runs ended at 43,008 updates with a 2,052-byte save and stable
memory after warmup (17 pages growable, 19 fixed including the reserved
heap). The final two modes copy exactly 32,768 bytes per batch and verify
the same counters. Across 7,168 fixed-array calls per context the adapter
reserved the projection buffer once. The variable preview constructs a
temporary list per call. Timing ranges overlap and these measurements do
not imply a guaranteed frame rate or a reduction in peak memory.

## Deadline for synchronous guest calls

Use [openWorkerSession](worker-session.mjs) with trusted bytes and
`{dispose: "dispose", timeoutMs: 5000, signal}`. Serve
[state-worker.mjs](state-worker.mjs) and [list-session.mjs](list-session.mjs)
beside the client module. Await each start, scalar query, update, stats or
close before issuing another call. Concurrent requests reject as busy.
The deadline covers startup and each call separately. Graceful close invokes
the disposer. An AbortSignal, synchronous terminate(), timeout or guest
failure destroys the instance, including pending state, without running
guest cleanup. Start a fresh session to recover. Timer delivery depends
on the calling event loop. A deadline cannot suspend a synchronous frame
for later resumption. Keep the isolated entry runner for untrusted bytes.

For independent roots with bounded polling and per-request cancellation,
see [cooperative task groups](task-group.md).

## Dedicated Worker sessions

[openWorkerSession](worker-session.mjs) runs the same trusted state adapter in
a dedicated module Worker. Each operation returns a promise except synchronous `terminate()`. Only one operation
may be in flight; a second rejects as busy. The deadline defaults to 5000 ms.
An abort, deadline, worker error or failed worker operation terminates the
session. Close is idempotent. A terminated session cannot be reused.

```js
import {openWorkerSession} from "./worker-session.mjs";

export async function roundTrip(bytes) {
    const options = {dispose: "dispose", maxBytes: 4096};
    const state = await openWorkerSession(bytes, options);
    let saved;
    try {
        await state.start("start", 32);
        await state.step("step", 3);
        await state.update("update", 2);
        const visible = new Uint32Array(16);
        await state.fillInto(visible, "fill", 0);
        saved = await state.query("save");
    } finally {
        await state.close();
    }
    const restored = await openWorkerSession(bytes, options);
    try {
        await restored.load("load", saved);
        return await restored.query("peek", 7);
    } finally {
        await restored.close();
    }
}
```

Load copies only the supplied typed view before transferring the copy.
`queryInto` and `fillInto` return the written element count and leave the
destination tail untouched. They never transfer or detach the caller's
buffer. Only the result prefix is transferred back. Destinations must remain
attached and large enough until the promise resolves. Shared, detached and
out-of-bounds views are rejected. Transfer limits and supported numeric types
match the local adapter. `stats()` measures guest memory and guest boundary
copies, excluding Worker message copies and scalar arguments.

Run the Chromium lifecycle checks against the record fixture.

```sh
mb build --lib --core --project benchmarks/record-session/project.toml --output /tmp/record.wasm
node crates/memobits-runner/web/worker-lifecycle.cjs /tmp/record.wasm
```

### Comparing local and Worker transport

From the repository root, build the record fixture and run the Chromium
benchmark with Playwright and its Chromium installed.

```sh
mb build --lib --core --project benchmarks/record-session/project.toml --output /tmp/record.wasm
node benchmarks/maturity/transport.mjs /tmp/record.wasm
```

The optional second argument selects a directory containing
`list-session.mjs`, `worker-session.mjs` and `state-worker.mjs` from an
installed SDK. Serve these files together when using the SDK in a browser.
The benchmark uses a loopback server and blocks requests to other origins.

The fixture has 128, 2048 or 16384 rows. Each case starts with a fresh session.
Three warmups precede 15 measured samples. The report identifies the fixture
by SHA-256 and records Chromium's version, p50 and p95 elapsed milliseconds.
Snapshot and reopen includes saving, closing, opening, loading and reading the
next value. The other cases time one projection, one whole-state save query,
eight updates of one, or one update of eight. Both update workloads advance
the counters by eight, while their tick counts differ. Session setup and
result checks are outside the measured interval except for the reopen case.
The direct path calls synchronous methods, while the Worker path awaits each
message. Small timings can fall below the browser clock's resolution.

Guest read and write counts cover typed payload bytes at the guest boundary.
Worker payload counts cover typed bytes sent between the caller and Worker,
excluding protocol fields, scalar values and the Wasm image cloned at each
open. Caller copy counts cover the additional typed copies for Worker loads
and writes to caller destinations. Worker `fillInto` also copies its result
from a temporary typed array into a transferable buffer. These figures are
logical copy counts, not measurements of browser-internal allocations.

The Worker compiles the module once per open and uses the same validated
signature contract as the direct adapter. A failed Worker operation retires
the session. A caller-side destination validation failure rejects that call
before sending a message, and a destination that becomes invalid while a
reply is pending is rejected without copying into it. The Worker adapter is
for trusted standalone state libraries. It cannot interrupt and resume a
synchronous guest call.
