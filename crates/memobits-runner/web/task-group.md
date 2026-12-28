# Cooperative task groups for trusted state libraries

[createTaskGroup](task-group.mjs) runs independent roots from the same trusted,
import-free Core library. Each root owns a fresh [typed session](state-session.md).
The browser receives scalar results only. Callers never receive a guest ticket
as a handle, a memory view or a guest reference. The host chooses which
requests to support. No language, package ABI or permission changes are needed.

The [timer example](../../../benchmarks/async-session/group.mjs) uses the
[existing guest](../../../benchmarks/async-session/src/jobs.mb) and its
[three-stage encoding](../../../docs/development/tasks.md#three-timers-two-polling-conventions).
From the repository root with Playwright and Chromium installed, run

```sh
mb build --lib --core --session --project benchmarks/async-session/project.toml --output target/async.wasm
node benchmarks/async-session/group.cjs target/async.wasm "$(command -v mb)"
```

The test checks both execution modes, including two roots that reuse the same
guest tickets, FIFO admission, retirement of duplicate and late replies,
capacity, host timeout, guest traps and group shutdown. It also builds a
temporary variant with a synchronous loop to check Worker abort and timeout.

## Starting and stopping

```js
import {createTaskGroup} from "./crates/memobits-runner/web/task-group.mjs";
import {protocol} from "./benchmarks/async-session/group.mjs";

export async function run(bytes) {
    const group = createTaskGroup(bytes, {
        worker: true, maxRoots: 2, turnsPerTick: 1,
        onRequest({value, reply, signal}) {
            const timer = setTimeout(() => reply(value === 4 ? 38 : 2), value);
            signal.addEventListener("abort", () => clearTimeout(timer), {once: true});
        },
    });
    try {
        const tree = group.start(protocol("tree"));
        const line = group.start(protocol("line"));
        return await Promise.all([tree.result, line.result]); // [42, 42]
    } finally {
        await group.close();
    }
}
```

Pass library bytes as a Uint8Array. The group takes a private copy.
Each protocol specifies a scalar-argument constructor `start`, an exclusive
`poll(ticket, reply, share state)` export, a consuming `dispose` export and
a synchronous `decode(code)` function. Pass any numeric constructor arguments
after the protocol. The session checks the actual export signatures.
The initial poll uses zeroes. Decode one of these steps per poll.

| Step | Scheduling |
| --- | --- |
| `{kind: "yield"}` | Rejoin the ready queue with zeroes on a later turn. |
| `{kind: "request", ticket, value}` | Park the root until a reply arrives. Tickets are positive u32 values. |
| `{kind: "done", value}` | Close the owner and resolve the numeric result. |

Request and completion values must be finite numbers. The host receives
`{id, value, reply, signal}` for each request. The ID identifies a root
within one group. Call `reply(u32)` to wake that root once. Each callback
belongs to one request. Invalid, duplicate and stale replies return false.
Retirement aborts the request signal on success as well as failure. Connect
it to the host operation to release timers or other resources. The scheduler
cannot cancel arbitrary external work that ignores the signal.

Each handle exposes `id`, `result` and `cancel()`. Observe the result promise
even for cancelled jobs. Cancellation rejects it with AbortError and affects
only that root. A trap invalidates only the offending instance. Close cancels
all remaining roots, waits for cleanup and returns their settled outcomes.
It is idempotent and rejects further starts.

## Bounds and isolation

| Option | Default | Limit |
| --- | --- | --- |
| maxRoots | 8 | 1–64 active instances including startup and disposal |
| turnsPerTick | 4 | 1–64 ready polls admitted per timer turn |
| maxPolls | 1024 | 1–4294967295 calls per root |
| requestTimeoutMs | 30000 | 1–2147483647 ms per host request |
| timeoutMs | 5000 | 1–2147483647 ms per Worker operation |

Ready roots run FIFO. A root has at most one poll or request outstanding.
Independent Workers may finish in a different order. Initialization and
disposal count against the root limit and run outside the poll queue.
Memory use scales with the number of active instances.

The default runs trusted, terminating guest calls on the current thread.
Neither polling budgets nor cancellation can interrupt synchronous code
there. Set `worker: true` for one dedicated Worker per root. In-flight
cancellation or deadline expiry terminates that Worker without a guest
destructor. Idle owners close normally. Browser timers depend on event
loop progress. Keep host callbacks short. For untrusted entry programs
use [isolated execution](README.md#isolated-execution).

The host snapshots the fields returned by the decoder once. A cancellation
during decoding prevents further request dispatch. If cancellation wins
before an operation's rejection is handled, the result reports AbortError.
After teardown starts, cancellation returns false. Host effects already
completed cannot be rolled back.
