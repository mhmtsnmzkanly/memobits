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
  exported. A record containing a Queue, IntMap or list of records cannot
  currently serve as the exported state.
- The JS boundary accepts i32, u32, f32 and f64 scalars. Numeric lists for
  save, load and projections use u8, u32 or f64. The same private buffer
  rules as [list sessions](list-session.md) apply. There is no raw state
  snapshot. A short query result leaves the destination tail untouched.
- `maxBytes` bounds each numeric transfer, up to 256 MiB. It does not cap
  allocations inside the guest. `stats()` exposes current Wasm pages,
  calls and copied list bytes read and written. This excludes scalar
  arguments, descriptors, internal storage, UI work and Worker messages.

## Reproduce

From the repository root with the release CLI, Node 20+, Playwright and
Chromium installed, run these commands in order.

```sh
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

## Reference measurement

Chromium 161.0.8219.4 ran the same stripped Core file in both contexts
(SHA-256 `1130382b4488cb6384e881f03f0ebdeaf07b6d78e9fd6dd0f0a3b2f387643be6`).
Values are milliseconds per batch, median (minimum–maximum) on one machine.

| Work per step | Page | Worker |
| --- | ---: | ---: |
| Owned move | 0.49 (0.385–0.67) | 0.445 (0.405–0.66) |
| Exclusive update | 0.4275 (0.375–0.83) | 0.415 (0.365–1.05) |
| Update and copy 512 counters | 2.2575 (2.045–2.955) | 2.08 (1.94–2.43) |
| Update and copy 16 counters | 0.855 (0.775–1.405) | 0.7825 (0.69–1.19) |
| Update and reuse a 16-counter buffer | 0.7125 (0.615–1.25) | 0.715 (0.615–0.925) |

Both runs ended at 35,840 updates and 17 Wasm pages with a 2,052-byte
save. The two 16-counter modes return the same data. Requesting a subset
reduces copied bytes per batch from 1,048,576 to 32,768 when only 16
counters are needed. Reusing the destination avoids a fresh JS result
array on each call. The guest still builds and releases a temporary list.
The ranges overlap, so these observations are not speed guarantees.
