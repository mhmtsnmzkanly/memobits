# Retaining numeric lists in a trusted browser library

Use [list-session.mjs](list-session.mjs) for a trusted, standalone Memobits
Core library with package interface version 12. The session is an opaque
owner of one list in one instance. This is a JavaScript adapter over the
existing package ABI. It adds no language feature, compiler switch, import
or platform grant. The generated web platform already keeps a Worker alive
between events. It does not automatically use this adapter.

## Call overhead

Each call validates scalar arguments and the export signature before
transferring ownership. Calls with both list descriptors and zero through
three leading scalars pass addresses directly. Other arities use the
general argument array. The adapter writes the two adjacent scratch
cells through one temporary view and clears the result cell before a
list return. It reads the returned descriptor and capacity from a fresh
view after the call, including when guest memory grew. It never retains
a JS view for a later call. Invalid arguments preserve the current list.
A trap or invalid result after entry retires the session.

## Choosing a boundary

A state update takes ownership of the last argument and returns the same
list type. The guest can reuse the allocation or replace it. A query takes
a final `borrow List<T>` and returns a scalar or a fresh owned numeric list.
Use an ordinary Memobits function to compute summaries. Keep domain records
and invariants inside that function. Avoid exporting an entire state to
answer a single question. A consuming export cannot be invoked as a query.

The [runnable library](../../../benchmarks/state-session/src/main.mb) implements
these operations. Given its trusted Wasm bytes, the following works in a
page module or a dedicated module Worker with the SDK alongside it.

```js
import {openListSession} from "./list-session.mjs";

export async function run(bytes) {
    const state = await openListSession(bytes, {maxBytes: 1024 * 1024});
    try {
        state.start("start", 2048);
        state.step("step", 5);
        const first = state.query("peek", 0);       // 5
        const pair = state.query("preview", 2);   // Uint32Array [5, 6]
        const tail = state.snapshot(2046, 2);      // Uint32Array [2051, 2052]
        return {first, pair, tail};
    } finally {
        state.close();
    }
}
```

- Initialize once using `start(name, ...scalars)` or `restore(typedArray)`.
  Restore also replaces an existing list of the same type. It copies the
  provided range, reusing sufficient owned capacity. Empty restore releases
  the old allocation. Run application-specific save validation separately.
- `step(name, ...scalars)` and `query(name, ...scalars)` supply the current
  owner or borrow automatically. Supported scalar arguments are finite
  i32, u32, f32 and f64 values with integer range checks. Scalar queries
  use these same result types. Lists support u8, u32 and f64 elements,
  represented by Uint8Array, Uint32Array and Float64Array.
- `snapshot(offset = 0, count = remaining)` measures both arguments in
  elements. A query list or snapshot is a fresh copy. It can be modified or
  [transferred to another thread](https://developer.mozilla.org/en-US/docs/Web/API/Web_Workers_API/Transferable_objects)
  independently. A transfer detaches the sending copy. The session never
  exports its WebAssembly.Memory. Views are recreated after operations that
  may [grow memory](https://developer.mozilla.org/en-US/docs/WebAssembly/Reference/JavaScript_interface/Memory/grow).
- `readInto(destination, offset = 0)` fills a reusable typed array with
  exactly its length in elements and returns the destination. This avoids
  allocating a new host buffer on each read. `queryInto(destination, name,
  ...scalars)` copies a borrowed query's list result into a matching typed
  array and returns the number of elements written. A short result leaves
  the tail untouched. A destination that is too small is untouched and
  raises RangeError after releasing the result. The session remains usable.
  Only reuse buffers after consumers finish. A transferred buffer must be
  returned to the sender or replaced before another read.
- `stats()` reports current Wasm pages, list length, export calls, list bytes
  read or written, and allocation and reuse counts for restores. It excludes
  scalar values, descriptor writes, unrelated guest allocations and Worker
  messages. Results are observed at call boundaries.
- `close()` releases the live owner and descriptor scratch space. Repeated
  close is harmless. Bad names, argument shapes, ranges and oversized input
  copies fail before transfer. A trap, allocator error, malformed result or
  oversized output retires the entire instance. Recovery requires a new
  session and a previously saved snapshot.

## Limits

Pass bytes from a trusted build. The adapter checks package metadata and
rejects imports. It does not authenticate binaries or sandbox arbitrary
code. It uses synchronous guest execution after initialization. A dedicated
Worker can be terminated by its owner. For untrusted entry programs use
[isolated execution](README.md#isolated-execution). The payload limit applies
per live list or copy, defaults to 256 MiB and may be lowered. It cannot
bound work, total allocations or memory growth inside an export. Only
private, attached typed arrays on little-endian hosts are accepted.
The flat list API excludes shared views, callbacks, nested lists, mutable
borrow parameters and cross-instance handles. For nested lists, records
and exclusive in-place updates see [typed state sessions](state-session.md).

## Reproduce

From the repository root with the release CLI, Node 20+, Playwright and
Chromium installed, run the following in order.

```sh
web=crates/memobits-runner/web
target/release/mb test --project benchmarks/state-session/project.toml
target/release/mb build --project benchmarks/state-session/project.toml --lib --core --strip --output target/state.wasm
node "$web/list-session-test.mjs" target/state.wasm
node benchmarks/state-session.mjs target/state.wasm
```

[Benchmark source](../../../benchmarks/state-session.mjs) runs four warmups
and twelve timed samples in alternating order. It verifies every final
element, list transfer volumes and a Worker snapshot transferred before heap
growth. The following are medians in milliseconds with observed min–max
for a full run on Chromium 161.0.8219.4 and Playwright 1.66.1. Each step
increments every word. Full round trip calls snapshot then restore. Both
use the same SDK, including restore capacity reuse. The partial read copies
the last 16 words. Compilation, startup and verification are outside timing.

| Elements × steps | Full round trip | Retained only | Full read into new array | Full read into reused array | Partial read |
| --- | ---: | ---: | ---: | ---: | ---: |
| 2,048 × 1,024 | 8.855 (7.80–10.645) | 3.065 (2.585–3.645) | 7.88 (6.87–11.71) | 3.05 (2.63–4.075) | 3.035 (2.91–3.845) |
| 16,384 × 256 | 12.818 (12.025–17.93) | 5.48 (4.47–9.095) | 13.503 (11.455–22.885) | 5.213 (4.95–6.775) | 5.065 (4.73–10.16) |

The smaller workload copied 16,384 bytes per step round trip, 8,192 with a
full read, 64 with a range, and zero list bytes when retained. The two
instances ended at 17 and 19 pages respectively. Results depend on browser
and hardware. The main benefit requires choosing what the UI actually needs.
