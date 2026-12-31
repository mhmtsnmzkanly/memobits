# Browser host

[Cooperative task groups](task-group.md) run independent roots in trusted
state sessions. The Worker option adds a deadline to each guest operation.

[Retained numeric list sessions](list-session.md) let a trusted Core library keep state in Wasm and return selected ranges or borrowed-query results.
[Typed state sessions](state-session.md) retain records, row lists and nested numeric lists in Wasm. They support exclusive updates, reusable fixed-array projections and restoring application-defined saves in a fresh instance.

For a persistent Queue and IntMap in one trusted instance, see the
[private port example](state-session.md#private-collection-owners).

The [generated platform](platform/README.md) exposes scoped browser services
to Memobits programs. See [event applications](../platform/README.md)
for native interoperability, local HTTP and WebSocket examples, a private
document cabinet and the multimedia guest. The following standalone
adapters retain their own permissions and entry points.


To build an application without writing JavaScript, start with the [Web platform](platform/README.md). It ships a separate builder, policy, bounded Worker and runnable notebook. Use the [hardware app](platform/hardware/README.md) to check device-dependent features. The examples below use the original host interfaces.

For a [browser application](../../../docs/compiler/browser-applications.md) with a button, Canvas 2D, WebGL, fetch and IndexedDB, open `app.html` after building. The [guest](app/src/main.mb) uses the same bytes in page and Worker modes.

For the shared native and browser contract, capability boundaries and
acceptance procedure, see [Embedded hosts](../../../docs/compiler/embedded-hosts.md).

From the workspace root, build the [pulse guest](pulse/src/main.mb) and
serve just the generated directory on loopback.

```sh
sh crates/memobits-runner/web/build.sh
python3 -m http.server --bind 127.0.0.1 --directory target/web 8000
```

Check the generated Core modules and their descriptor hashes with
`node crates/memobits-runner/web/build-check.cjs`. The build explicitly
selects Core because the descriptor builder accepts standalone Core modules.

Open [the probe](http://127.0.0.1:8000/) and expect three frames, each
printing `Host i32: 42` and returning 42. Stop the server with Ctrl+C.
For automation, install Playwright 1.65.1 and its Chromium, Firefox and
WebKit browsers in the test environment. With `playwright` on Node's
module path, run `node crates/memobits-runner/web/smoke.cjs` after the
build. It serves only the fixture files through intercepted requests.

For a same-artifact comparison using the installed Playwright Chromium,
run `node crates/memobits-runner/web/parity.cjs`. It compares CLI and browser
results for the same pulse bytes across grant combinations and checks the
SHA-256 digest before and after execution.

For trusted bounded, capability-free applications returning a plain i32,
build once with `mb build --core` and create the descriptor using
`mb web-descriptor FILE.wasm`. Pass the same artifact and descriptor
to the CLI and Chromium comparison. For example, after building the parser
into a temporary directory:

```sh
artifact_dir=$(mktemp -d)
target/debug/mb build --core --project examples/apps/reading-parser/project.toml --output "$artifact_dir/parser.wasm"
target/debug/mb web-descriptor "$artifact_dir/parser.wasm" > "$artifact_dir/parser.web.json"
node crates/memobits-runner/web/verify-core.cjs "$artifact_dir/parser.wasm" "$artifact_dir/parser.web.json" 42
```

The comparison checks the digest and repeats the call 100 times on the same
browser instance. It uses the existing adapter and requires Playwright
Chromium. Fixed-memory workloads that allocate internally must release
their temporary storage to keep succeeding across calls.

## Shared semantics

The CLI and [standalone descriptor tool](../examples/web_descriptor.rs)
share the [descriptor builder](../src/lib.rs). It uses the native
loader to verify the application header and any locator. It projects the
startup requests and Wasm digest into a separate trusted build file.
The page supplies grants. The [adapter](host.mjs) snapshots the intersection
and checks the bytes before instantiation. Only use files from a trusted
build. A digest cannot authenticate a descriptor controlled by a guest.

Run `target/debug/mb run target/web/pulse.wasm --allow monotonic` and
add grants in order. Compare the native result to the browser test.

| Grants | Result |
| --- | --- |
| Missing monotonic | Startup fails |
| monotonic | 1 |
| Add wall | 2 |
| Add random | 4 |
| Add console with a text sink | 42 |

The DOM sink accepts UTF-8 string, scalar and integer writes, synchronous flush and
nonterminal queries. Elapsed time starts at launch. Converting the browser
clock to nanoseconds preserves the unit, with no guarantee of nanosecond
precision. Unsupported imports fail before instantiation.

## Synchronous browser limits

Use trusted, bounded, dependency-free core Wasm applications with a
zero-argument `main::main` returning a plain i32. The SDK reuses
the CLI profile. It introduces no web target or general artifact portability
guarantee. The JS adapter assumes the compiler's scalar signatures. It
does not implement native fuel limits, component lifting or blocking stdin.

The host keeps one instance. Each [animation frame](https://developer.mozilla.org/en-US/docs/Web/API/Window/requestAnimationFrame)
calls a synchronous step. Return false from the receiver or call the
returned cancellation function to stop scheduling. A thrown exception
ends the loop. Background tabs may suspend frames. A long guest call
blocks the UI and cannot be cancelled mid-step. Use a secure context
for the digest and permit [Wasm compilation](https://developer.mozilla.org/en-US/docs/WebAssembly/Reference/JavaScript_interface/instantiate_static)
in the page policy.

## Five notes

Use the same build and server, then open [Five notes](http://127.0.0.1:8000/keys.html).
Press A, S, D, F or G, or hold a pad. The [guest](keys/src/main.mb)
maps one active key to a pitch. The [page](keys.mjs) samples the latest
key each frame, paints only changes and reuses one oscillator and gain
node. The most recent press wins. Releasing an earlier key leaves the
new note playing. Losing focus silences the instrument immediately,
even if the browser suspends frames.

The page creates audio on the first user gesture. A press shorter than
one frame may be missed. A sequencer would need timestamped input events
and scheduled audio. Keep these policies in the embedding application
until multiple consumers need the same interface. The three scalar
callbacks suffice for this instrument. The page supplies all three at
startup or declines the optional custom service. A partial grant fails
before the first frame.

Run `target/debug/mb test --project crates/memobits-runner/web/keys/project.toml`
to check the pitch boundaries. Without callbacks,
`target/debug/mb run target/web/keys.wasm` returns 0. The browser smoke
test exercises keyboard overlap, pointer capture, focus loss, canvas
pixels, denial and incomplete registration. A device-free Web Audio
render checks both peak volume and the fade to silence. Physical speaker
output and device latency require separate manual checks.

## Web SDK

Import [host.mjs](host.mjs) from a secure context (HTTPS or loopback).
The same module works in a browser module worker. Supply a trusted build
descriptor generated by the native descriptor builder and the matching bytes.
The descriptor lists required and optional capabilities and the SHA-256 digest.
A digest verifies correspondence with the descriptor, not its authenticity.

```js
import {createHost} from "./host.mjs";

const bytes = await (await fetch("./app.wasm")).arrayBuffer();
const descriptor = await (await fetch("./app.web.json")).json();
const host = await createHost(bytes, descriptor, {
    allow: ["console"],
    write: text => console.log(text),
});
try {
    const result = host.call("main");
    console.log(result, host.memoryBytes());
} finally {
    host.close();
}
```

Imports are synchronous. Capabilities require an explicit grant and a provider.
Console requires a write callback. The custom provider is supplied through
`custom` as a map of operation names to functions. Provide browser UI services
through your own message protocol when running in a worker. The SDK never
provides DOM access.

`call(name, ...args)` invokes a Wasm function using JavaScript's Wasm scalar
conventions, including BigInt for i64. Exceptions propagate to the caller.
`close()` releases the SDK's instance reference and prevents further calls.
An exception from a guest call also closes the host, including exceptions
raised by a host callback.
The compatibility `launch` interface returns a callable main step with a
`close` method.

`memoryBytes()` reports the current size of exported linear memory, or null
when the module keeps memory private. `readBytes(offset, length)` copies
from exported memory and `writeBytes(offset, bytes)` copies into it. These
operations check bounds and refresh the buffer after growth. The caller must
respect the guest's allocation, ownership and lifetime contracts. Writes are
denied by default. A trusted embedding may pass `writableRegions` as an array
of `{offset, length}` ranges when it owns those guest buffers and has verified
their lifetimes. The SDK snapshots these ranges at creation. A write must fit
within one range and within the current memory bounds. The embedding must close
the host before those ranges cease to be writable. Package and entry ABI exports are
recognized for memory access; their allocation and result protocols still
belong to the caller.

## Chromium acceptance

Install Playwright and Chromium in the test environment, then run

```sh
node crates/memobits-runner/web/verify-browser.cjs app.wasm 42 app.web.json
```

The descriptor argument may be omitted for trusted capability-free modules.
The runner serves the same artifact on loopback and invokes it on the main
thread and in a module worker. It checks the result, repeated calls, digest
rejection and closed-host behavior. Both threads also run synthetic host
contract checks. Run them independently in Node with
`node crates/memobits-runner/web/contract-test.cjs`.
The JSON report includes SHA-256, output,
elapsed milliseconds and exported memory sizes. Private memory sizes are
unavailable. Required capabilities are granted for this test, with console
output captured. Use `CHROMIUM_PATH` to select an installed Chromium executable.
The probe is intended for trusted bounded guests. It provides no instruction
fuel limit or interruption of a synchronous guest call.

For a negative capability test, replace the result argument with
`deny:env` and supply a descriptor requiring `env`. The probe checks the
specific startup error in both contexts. The [acceptance script](../../../docs/compiler/tools/embedded_hosts.py)
builds such a native guest and tests its grant and denial paths.

## Isolated execution

For a single potentially faulty Core module, use the one-shot worker API.

```js
import {runIsolated} from "./isolated.mjs";

const controller = new AbortController();
const {result, output} = await runIsolated(bytes, descriptor, {
    allow: ["console"],
    signal: controller.signal,
    timeoutMs: 2000,
    moduleBytes: 4 * 1024 * 1024,
    memoryPages: 256,
    outputBytes: 65536,
});
```

The deadline includes worker startup, compilation and execution. Cancellation,
timeout, traps and protocol errors terminate the worker and reject the promise.
Each invocation creates a fresh instance and returns a signed i32 and UTF-8
text output. The descriptor must come from a trusted build. Grants are explicit.
Custom callbacks, binary output, guest memory access and persistent instances
are unavailable through this API.

The worker checks the module size and requires at most one declared,
unshared 32-bit memory with an explicit maximum within the page budget.
Imported memories and tables, and declared tables, are rejected. Growth beyond
the declared maximum follows Wasm semantics and returns -1. The worker limits
text output in UTF-8 bytes. This provides a termination boundary and limits
linear memory. Browser engine compilation and other engine allocations have
no hard process memory quota. Browser scheduling can delay timeout delivery.
Use process isolation for strict operating-system resource limits.

Run the Chromium checks with Playwright on the Node module path.

```sh
node crates/memobits-runner/web/isolated-test.cjs
```

The isolated ABI requires `main: () -> i32`. It accepts scalar function
types and the following imports with their exact signatures.

| Import module | Function | Signature |
| --- | --- | --- |
| memobits:console | write_i32, write_scalar, flush | (i32) → () |
| memobits:console | is_terminal | (i32) → i32 |
| memobits:console | console_granted | () → i32 |
| memobits:wall | unix_ms | () → i64 |
| memobits:monotonic | elapsed_ns | () → i64 |
| memobits:random | next_u32 | () → i32 |
| memobits:wall, memobits:monotonic, memobits:random | granted | () → i32 |

Run the isolated checks against an additional trusted artifact with

```sh
node crates/memobits-runner/web/isolated-test.cjs app.wasm app.web.json 42
```

## Binary console output

The trusted SDK accepts an optional `writeByte` callback for
`memobits:console.write_byte`. Grant `console` explicitly and supply the
callback to receive integers in the range 0–255. Text output still requires
`write`. For text, `write_str(offset, length)` checks the current exported
memory range and decodes strict UTF-8, preserving an initial BOM. The sink
receives a string and retains no guest memory. This operation is available
in trusted page and Worker sessions only. The isolated ABI remains scalar.
Bulk binary writes from guest memory are unsupported.

The PNG acceptance harness captures bytes on the page and in a module worker,
checks their SHA-256 digest and decodes the image in Chromium.

```sh
node crates/memobits-runner/web/verify-png.cjs app.wasm app.web.json EXPECTED_PNG_SHA256
```
