# Web v2 transport

The browser owns the policy and broker. `session.mjs` exports
`start(bytes, descriptor, root, policy, {worker, timeoutMs, signal, onResult,
onError, hostServices})`. Worker mode is the default. The returned object has `close()`
and `stats()`. Each turn calls the same Wasm instance's `main`, preserving
guest-owned state. Events are serialized and commands are applied after the
turn returns. A trap, deadline, cancellation or queue overflow closes the
session and releases browser resources. Initialization is also timed.
Trusted main-thread mode cannot interrupt synchronous Wasm and is unsuitable
for untrusted guests.

The descriptor must request only required custom imports and match the
SHA-256 digest. The v2 inspector allows only the declared scalar wire
operations and an i32-returning main. It rejects Wasm start functions,
unbounded or shared memory and tables. Defaults are 4 MiB per module and 256 memory pages.
See [configurable budgets](advanced.md#budgets-and-isolation). The browser never exposes guest memory to the broker.
The existing v1 host and isolated runner retain their own contracts.

`wire.mb` provides text commands, event forwarding and a binary builder.
The begin/push/finish imports carry six signed i32 arguments and up to
three little-endian bytes per scalar push. Text is strictly validated UTF-8.
`wire::word(offset)` calls `wire_word` and reads up to three bytes in
little-endian order. Missing high bytes are zero. A negative offset or an
offset at or past the end returns -1. Use `wire::len()` to distinguish
zero padding from payload bytes. The length stays fixed during a turn.
See the [binary probe](../../platform/fixtures/wire-word/src/main.mb).
A turn permits 128 commands
and 1 MiB of total payload by default. Events are limited to 1 MiB each, with at most
128 queued events and 4 MiB of queued payload by default. Worker termination interrupts
a stuck turn. The broker applies separate capability and resource limits.

`is_binary()` distinguishes event payloads. `event_text()` copies up to
4096 bytes into an owned UTF-8 string, returning Error code 1 for oversized
input, 2 for binary input or 3 for invalid bytes. Use `event` to forward
larger payloads without constructing a guest string.

`wire_forward(offset, count)` copies a range from the current event into
an open command in one host call. Its binary flag must match the input.
Negative and out-of-range slices, malformed UTF-8 at finish, and quota
overruns reject the turn. A command is limited to 1 MiB even with a larger
aggregate turn budget. The [native adapter](../../platform/README.md)
implements the same operation. Use the SDK and host from the same revision
when building new modules. Older modules using only scalar pushes still run.

## Buffer ownership

The broker snapshots the visible bytes of a binary event in a fresh
`Uint8Array`. The session owns that snapshot. It counts the bytes against
the queue until dispatch. Mutating or detaching the original after enqueue
cannot change the snapshot. A shared source still needs producer-side
synchronization if another thread writes during the copy.

The Worker path transfers the snapshot when dequeuing and transfers each
nonempty binary result back after the turn. Transfer detaches the sender's
private buffer. The page path consumes the snapshot locally. Neither path
transfers the caller's storage or guest memory. Zero-length binary events
keep their mode. FIFO order, handle checks and cancellation rules are unchanged.

Beginning a command allocates no payload storage. Scalar pushes share one
lazy scratch buffer of at most 256 bytes per turn. Forwarding first copies
the requested range into exact storage. Subsequent writes may grow the
buffer within command and turn limits. Strict text decoding reads the used
range directly. Binary commands take their exact private buffer or a copy
of the used range if the buffer is shared scratch or has spare capacity.
The transport clears the current event, scratch and unfinished batch on
return or failure. Aborting direct startup also closes a transport that
finishes initialization after cancellation.

## Multi-event transfers

For [network and file streams](services.md), accept one piece and request
the next after the destination reports success. For [capture](graphics.md),
acknowledge data only when the consumer has room. The finite queue is a
last line of defense. It does not provide flow control by itself. Forwarding
copies bytes across the wire. Browser fetch, codec and GPU allocations are
outside Wasm linear memory. Measure both when choosing device budgets.
See the [Streams Standard](https://streams.spec.whatwg.org/#backpressure).
