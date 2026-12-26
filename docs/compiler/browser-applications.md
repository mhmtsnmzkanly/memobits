# Browser applications and asynchronous host calls

This page describes the original `startWebApp` interface and its limits. For new projects, see the [Web platform](../../crates/memobits-runner/web/platform/README.md) with a generated shell, packed transfers and a persistent Worker with per-turn deadlines. The two import sets are distinct. The newer
[portable application examples](../../crates/memobits-runner/platform/README.md)
use the v2 wire imports with both the browser and the native `platform`
command. The original adapter below remains browser-only.

## Where the boundary lives

A browser application uses a standalone Core Wasm file built with the CLI
entry profile. Its manifest declares a required `custom` service and names
each [scalar import](../language/builtins-and-stdlib.md#custom-host-functions).
The descriptor generated from that artifact binds the bytes to a SHA-256
digest and lists the requested service. Deliver the descriptor and host
code through a trusted channel. A digest supplied by the guest cannot
authenticate it.

The browser supplies those imports through the existing
[createHost adapter](../../crates/memobits-runner/web/host.mjs).
The application adapter restricts which services those imports may use.
The two checks serve different purposes. A custom import must exist and
the page must authorize the requested operation. The native CLI has no
browser callback registry. Its `--allow all` option cannot create one.

This design leaves the compiler, Core library, artifact header, entry
signature and native permission names unchanged. It adds no browser
objects to guest memory. An application that uses these imports needs a
compatible provider. A generic Core program with no web imports continues
to run as before.

## A turn of the event loop

A normal [Wasm JavaScript import](https://webassembly.github.io/spec/js-api/)
returns its declared value when called. Returning a JavaScript Promise
from an ordinary integer import does not suspend the guest. The
[JS Promise Integration API](https://v8.dev/blog/jspi) would require a
different embedding contract. The browser adapter uses explicit completion
events across browsers and does not require that API.

1. The host selects an event and calls `main()` on the existing instance.
2. The guest reads the event and submits bounded operations through
   scalar imports. The handler returns to the browser.
3. The page applies UI commands and starts asynchronous work. It waits
   for the browser outside the synchronous Wasm call.
4. A result or error schedules another invocation. The guest uses the
   request identifier to decide what to do next. Independent requests
   can finish in a different order.

Do not spin inside `main()` waiting for a result. A long synchronous
handler occupies the thread that runs it. In particular a timer on the
page cannot interrupt a synchronous page call.

## Browser authority

The page owns the mounting point, elements, event listeners and graphics
contexts in both execution modes. A dedicated Worker communicates through
[structured messages](https://html.spec.whatwg.org/multipage/workers.html).
It never receives a DOM node. Guest text is inserted using
[textContent](https://developer.mozilla.org/en-US/docs/Web/API/Node/textContent).
A string containing markup therefore stays text. The bridge exposes a
small set of styles and drawing commands, with no script evaluator, HTML
parser, selector engine or arbitrary CSS setter.

An endpoint is configured by the host. A request is subject to both the
page policy and the [Fetch rules](https://fetch.spec.whatwg.org/) including
CORS. The browser can contact an authorized origin even if CORS later
prevents reading its response. CORS alone cannot constrain destinations.
The demonstration uses only a loopback server.

[IndexedDB](https://www.w3.org/TR/IndexedDB-3/) belongs to the browser
origin. An application namespace scopes the callback API inside that
origin. Scripts with direct access to the same origin can still access its
database. Treat persistence as best effort. Private browsing, storage policy,
eviction and quota errors can affect availability. Closing a session
releases its live resources and leaves committed application data in place.

## Execution choices

| Property | Trusted page | Trusted application Worker | Isolated Worker |
| --- | --- | --- | --- |
| Guest lifetime | Reused across events | Reused across events | One call |
| Page access | Host applies commands | Page receives commands | None |
| Fetch and storage | Explicit policy | Page broker with the same policy | None |
| Arbitrary custom callbacks | Only the installed application operations | Only the installed application operations | Rejected |
| Termination | Handler must return | Worker can be terminated | Deadline and cancellation |
| Guest memory | Private, scalar transfers | Private, scalar transfers | Bounded declared maximum |

For untrusted modules use the [isolated API](../../crates/memobits-runner/web/README.md#isolated-execution).
The persistent application modes assume trusted, terminating event handlers.
A Worker keeps guest computation off the UI thread. It does not provide
a separate origin or a browser process memory quota.

## Guest interfaces

The [manifest](../../crates/memobits-runner/web/app/project.toml) fixes each
import signature. The [web module](../../crates/memobits-runner/web/app/src/web.mb)
turns those numeric imports into typed operations. Copy both when adapting
the [example](../../crates/memobits-runner/web/app/src/main.mb). The module is
a browser adapter and has no automatic prelude registration.

| Guest operation | Policy grant | Effect |
| --- | --- | --- |
| `button`, `label`, `Node.listen` | `dom` | Create a button or text container, subscribe to a click |
| `Node.text`, `event_text`, `color`, `background`, `font_size` | `dom` | Replace leaf text or set one checked style |
| `canvas`, `Canvas.color`, `Canvas.rect` | `canvas` | Allocate a 2D surface, set fill color and [fill a rectangle](https://developer.mozilla.org/en-US/docs/Web/API/CanvasRenderingContext2D/fillRect) |
| `gl_canvas`, `GlCanvas.clear`, `GlCanvas.triangle` | `webgl` | Allocate a WebGL context, clear it and draw a colored triangle |
| `fetch` | `network` | Request a host-selected endpoint by number |
| `put`, `put_event`, `get`, `delete` | `storage` | Use a host-selected IndexedDB namespace and numeric key set |

The application chooses a live handle ID in 1–64. Parent 0 designates the
mounting point. Only a label can contain other handles. A handle is a local
name, not a DOM pointer. The page verifies the kind and liveness of each
target. Calling `release()` removes the resource and its descendants.
Avoid reusing an ID until all events for its previous use have been handled.
A constructor submits a command. The returned wrapper does not prove that
the browser allocated the resource.

The broker schedules `Start` on launch, `Click` with the subscribed handle,
`Complete` with a request ID and status, and `Failure` on a rejected command.
The guest must check the status before using returned text. Choose distinct
positive request IDs while work is pending. The sample uses 10 for the
read, 11 for the write and 12 for the subsequent readback. It starts
the readback only after the write transaction
[completes](https://developer.mozilla.org/en-US/docs/Web/API/IDBTransaction/complete_event).
The guest should return after handling an error. Retrying a denied command
on every failure can generate an indefinite event loop.

The event remains available for the current call. Strings cross the
boundary as bounded UTF-8 octets through scalar callbacks. This works with
a private memory and cannot retain a stale typed array after memory growth.
It costs one or more calls per byte. Use it for short labels and small
responses. It is unsuitable for large assets or frame streaming.

## Policy and resource limits

Pass a dedicated empty HTML container as the root. The browser integration
owns the container and chooses trusted module bytes, descriptor, grants
and routes. To embed the example in an existing application, import
[startWebApp](../../crates/memobits-runner/web/web-services.mjs) alongside
the other SDK modules.

```js
import {startWebApp} from "./web-services.mjs";

const session = await startWebApp(bytes, descriptor, root, {
    grants: ["dom", "canvas", "webgl", "network", "storage"],
    endpoints: {1: "./app-data.txt"},
    storage: {namespace: "example", keys: [1]},
}, {worker: true, onError: error => console.error(error)});

window.addEventListener("pagehide", () => session.close(), {once: true});
```

The policy is captured at launch. Missing grants deny operations. The
callback registry is a trusted part of the embedding. Do not pass
untrusted scripts a reference to it or to the root.

| Boundary | Behavior |
| --- | --- |
| Session | One event at a time, up to 128 queued events and 128 commands per turn. Close discards queued events. |
| Text | Up to 4,096 UTF-8 bytes per staged string, downloaded response or stored value. Invalid input is rejected. |
| UI | Up to 64 active handles. Colors use six hexadecimal digits after `#`. Font sizes range from 8 to 96 pixels. |
| Drawing | Canvas dimensions are 1–1,024 pixels per axis. WebGL uses a fixed palette, host shader source and a reusable buffer. |
| Requests | Up to 16 outstanding operations, each with a ten-second timer. A timer may fire late if the browser is busy. |
| Network | GET only. Up to 32 starts per ten seconds per session. No redirects, credentials or referrer. |
| Storage | A 1–64 character namespace of lowercase ASCII letters, digits, underscores or hyphens. Only configured integer keys in 1–64 are accepted. |

The endpoint map selects complete URLs. Same-origin endpoints are permitted
when configured. Cross-origin access also requires the exact serialized
origin in the policy's `origins` array and a successful CORS response.
HTTPS is required except for HTTP on localhost, 127.0.0.1 and [::1].
These limits apply to guest-visible response bytes. Browser networking
and database internals have their own memory and quota policies.

`GlCanvas.triangle` takes three pixel coordinate pairs and a `GlColor`.
The origin is the top left. The broker translates positions to clip space,
[draws three vertices](https://developer.mozilla.org/en-US/docs/Web/API/WebGLRenderingContext/drawArrays)
and owns shader compilation, buffer and program cleanup. Context creation
can fail on a browser with WebGL disabled or insufficient GPU resources.
This API exposes a small drawing vocabulary. It does not expose shader
source, arbitrary WebGL objects, textures, raw DOM or executable strings.

`event_len()` gives the response length and `event_byte(index)` returns an
optional octet. `Node.event_text()` displays a response without interpreting
it as markup. `put_event` stores the current response. `Status` distinguishes
`Ok`, `Denied`, `Invalid`, `Failed`, `Limited` and `Missing`.
An async network failure, invalid response, timeout or database failure
uses `Failed`. A missing storage key uses `Missing`. Invalid arguments or
stale handles use `Invalid`. A policy denial uses `Denied`.

`session.stats()` reports active handle and pending operation counts and
whether the session is closed. `session.close()` is idempotent. It aborts
pending requests and transactions, stops event delivery, removes the
guest's nodes and listeners, releases graphics resources and closes the
instance or terminates its Worker. A completed write can persist after
close. A command batch is ordered and is not a database transaction.

## Reproduce on loopback

From the repository root, build the browser distribution and serve the
generated directory. The build script selects the CLI without default
features. Rebuild the default CLI before native Wasmtime testing.

```sh
sh crates/memobits-runner/web/build.sh
python3 -m http.server --bind 127.0.0.1 --directory target/web 8000
```

Visit [Worker mode](http://127.0.0.1:8000/app.html) or
[page mode](http://127.0.0.1:8000/app.html?main). Click **Read and save**.
The status changes from Ready to Saved local response after the local GET,
write and readback. The example also draws a red rectangle and a red
triangle over green. It needs a secure context such as loopback, a browser
with WebGL and IndexedDB, and a content policy allowing the application
scripts, module Worker and Wasm compilation.

With Playwright and Chromium installed and Playwright on Node's module
path, run the [browser checks](../../crates/memobits-runner/web/verify-web-services.cjs).

```sh
node crates/memobits-runner/web/verify-web-services.cjs target/web/app.wasm target/web/app.web.json
node crates/memobits-runner/web/contract-test.cjs
node crates/memobits-runner/web/isolated-test.cjs
cargo build --locked -p memobits-cli -p memobits-runner --bins --example web_descriptor
```

## Acceptance evidence

The example built to 11,146 bytes with both CLI feature sets. Both builds
and both Chromium execution modes used SHA-256
`9587c7b38fedfab0e805c4b463ebf3bdac6cc5693e33d9d86750d2fb5ff360f4`.
This identifies the tested artifact. Regenerate the descriptor when rebuilding.

| Environment | Observed result |
| --- | --- |
| Chromium page and application Worker | Click, local GET, IndexedDB write and read, green status text, red 2D pixel and red triangle on green. No grants prevented UI creation. |
| Chromium page broker tested directly | Checked wrong and released handles, malformed UTF-8 recovery, CORS on a second loopback port, redirect and HTTP failures, storage permissions, request limits and cleanup. |
| Isolated Worker ABI check | Rejected `memobits:custom.button` before execution. No interactive application support. |
| Native CLI with Wasmi and Wasmtime | Both returned `PE004` for the required custom service even with `--allow all`. |
| Component | No browser application adapter. The example targets standalone Core Wasm. |
