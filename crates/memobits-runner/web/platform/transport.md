# Web v2 transport

The browser owns the policy and broker. `session.mjs` exports
`start(bytes, descriptor, root, policy, {worker, timeoutMs, signal, onResult,
onError})`. Worker mode is the default. The returned object has `close()`
and `stats()`. Each turn calls the same Wasm instance's `main`, preserving
guest-owned state. Events are serialized and commands are applied after the
turn returns. A trap, deadline, cancellation or queue overflow closes the
session and releases browser resources. Initialization is also timed.
Trusted main-thread mode cannot interrupt synchronous Wasm and is unsuitable
for untrusted guests.

The descriptor must request only required custom imports and match the
SHA-256 digest. The v2 inspector allows only the declared scalar wire
operations and an i32-returning main. It rejects Wasm start functions,
unbounded or shared memory and tables. Module size is limited to 4 MiB and
memory to 256 pages. The browser never exposes guest memory to the broker.
The existing v1 host and isolated runner retain their own contracts.

`wire.mb` provides text commands, event forwarding and a binary builder.
The begin/push/finish imports carry six signed i32 arguments and up to
three little-endian bytes per scalar push. Text is strictly validated UTF-8.
`wire_word` reads up to three bytes at an offset. A turn permits 128 commands
and 1 MiB of total payload. Events are limited to 1 MiB each, with at most
128 queued events and 4 MiB of queued payload. Worker termination interrupts
a stuck turn. The broker applies separate capability and resource limits.

`is_binary()` distinguishes event payloads. `event_text()` copies up to
4096 bytes into an owned UTF-8 string, returning Error code 1 for oversized
input, 2 for binary input or 3 for invalid bytes. Use `event` to forward
larger payloads without constructing a guest string.

## Multi-event transfers

For [network and file streams](services.md), accept one piece and request
the next after the destination reports success. For [capture](graphics.md),
acknowledge data only when the consumer has room. The finite queue is a
last line of defense. It does not provide flow control by itself. Forwarding
copies bytes across the wire. Browser fetch, codec and GPU allocations are
outside Wasm linear memory. Measure both when choosing device budgets.
See the [Streams Standard](https://streams.spec.whatwg.org/#backpressure).
