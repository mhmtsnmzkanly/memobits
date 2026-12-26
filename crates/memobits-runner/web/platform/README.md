# Memobits Web applications

Write application behavior and UI in Memobits. Declare the browser services
that the application is allowed to use in a JSON file. The SDK supplies the
HTML shell, JavaScript runtime, Worker and optional offline support. Application
authors do not need to write JavaScript or HTML.

## Start with the notebook

Run these commands in the workspace root with Python 3 and a Rust toolchain.
Choose new output directories for each build. Serve only the generated
application directory on a dedicated origin.

```sh
web=crates/memobits-runner/web/platform
cargo build --locked -p memobits-cli --bin mb -p memobits-runner --example web_descriptor
python3 "$web/build.py" "$web/example" target/web-platform
python3 -m http.server --bind 127.0.0.1 --directory target/web-platform 8000
```

Open [the local notebook](http://127.0.0.1:8000/), type a note, save it,
reload and edit or delete it. The example has three independent slots.
Each slot uses a separate IndexedDB key. Storage stays in that browser
profile and origin. Changing the port selects another origin.

To create an application, copy [example](example) to a new project directory.
Edit [src/main.mb](example/src/main.mb) and [policy.json](example/policy.json).
Build that directory with the same command and a fresh output path.
See the [builder](build.md) for inputs, generated files and offline updates.

## Choose an API

Start with [web](web.md) for typed request, endpoint, key, element and canvas
handles. Its [source](web.mb) also defines method, format, status and event
enums. The [probe](probe/src/main.mb) shows how the typed API and the
specialized modules work together. For example, the guest can submit an
HTTP request with a finite timeout and a text response using
`request.fetch(web::Method::Get, web::endpoint(1), 2000, web::Format::Text, "")`
after `let request := web::request(10)`. Grant `network` and set
`"endpoints": {"1": "./message.txt"}` in the policy, then place the text file
under `public/`. A completion arrives with request ID 10.

Use the dedicated modules for operations outside the typed subset. They
also expose integer IDs, options and raw event tags. Declaring an ID in a
guest never grants authority over the associated resource.

## How to handle an event

The host invokes `main() -> i32` once at startup and again for each event.
Read `wire::kind()`, `wire::id()` and `wire::status()` in that call. Kind 0
initializes the UI. For instance, `ui::button(1, 0, "Save")` creates handle 1
under the root and `ui::on_click(1)` subscribes to clicks. Check the event
kind and handle before acting. An immediate rejection generates kind 3.
A completed HTTP, file or storage request generates kind 2 with its request
ID. Handle nonzero statuses before consuming the payload. Other services
have their own event kinds.

A handler submits commands and returns. The broker processes the commands
in order. Async requests can complete out of order. Keep request IDs unique
while pending. A returned handler status does not roll back earlier commands.
Avoid retrying on every failure. For an atomic storage update use a batch.
Events are temporary. Forward the payload during the same call, or save the
data in bounded session state or IndexedDB. Use fresh element IDs when
old events might still be queued. The host checks handles at use time.

## API map

| Application task | Memobits module | Guide and Chromium checks |
| --- | --- | --- |
| Typed requests, statuses, elements and drawing handles | [web](web.mb) | [Typed API](web.md) · [guest checks](probe.cjs) |
| Forms, controls, layout, animation and interaction | [ui](ui.mb) | [UI](ui.md) · [tests](ui.cjs) |
| UTF-8 and binary transfer, bounded execution | [wire](wire.mb) | [Transport](transport.md) · [tests](security.cjs) |
| HTTP, WebSocket, file selection, downloads and IndexedDB | [services](services.mb) | [Services](services.md) · [tests](services.cjs) |
| Canvas, WebGL2, WebGPU, media playback and capture | [graphics](graphics.mb) | [Graphics](graphics.md) · [tests](graphics.cjs) |
| Timers, frames, clipboard, notifications, routes, components and reactive state | [system](system.mb) | [System](system.md) · [tests](system.cjs) |
| Offline shell and installation metadata | [Policy](example/policy.json) | [Build](build.md) · [end-to-end tests](verify.cjs) |

The [integration probe](probe/src/main.mb) combines modules in one real
guest. Its [checks](probe.cjs) complement the individual browser tests,
which exercise the broker directly to cover rejected commands and edge cases.

## Security and portability

* Review the grants, endpoints, methods, assets and storage keys as host
  policy. Deploy the runtime, policy, Wasm and descriptor together from a
  trusted source. A matching hash verifies the pairing. It cannot authenticate
  a malicious replacement of both files. Do not accept policy from an
  untrusted guest or from query parameters.
* The default application Worker has a deadline for initialization and each
  turn. It can use only the narrow wire imports. The page owns the DOM,
  grants, handles and browser resources. Workers share the origin. The memory
  and traffic limits cannot bound all browser, decoder, device or GPU memory.
  Use a separate origin and minimal grants. Keep the
  [one-shot isolated runner](../README.md#isolated-execution) for unknown
  jobs that should have no interactive authority. Direct page execution
  requires trusted terminating code.
* Browser permissions still apply. [User activation](https://developer.mozilla.org/en-US/docs/Web/Security/Defenses/User_activation)
  can expire during event delivery. Handle denial and feature absence.
  [Capture](https://developer.mozilla.org/en-US/docs/Web/API/MediaDevices/getUserMedia)
  requires a secure context and permission. [WebGPU](https://developer.mozilla.org/en-US/docs/Web/API/WebGPU_API)
  requires an available adapter. The host provides a bounded drawing API,
  with fixed shader programs and validated parameters.
* Serve over HTTPS or local loopback. [Service workers](https://developer.mozilla.org/en-US/docs/Web/API/ServiceWorkerContainer/register)
  control their registered scope beyond a single page lifetime. Reserve
  the entire scope for one application. Offline support does not guarantee
  durable storage, background synchronization or an installation prompt.
* The build uses existing scalar custom imports in standalone Core Wasm.
  The CLI and Component hosts do not provide this browser adapter.
  [Earlier browser applications](../../../../docs/compiler/browser-applications.md)
  retain their separate callback interface and limits.

## Limits to plan for

| Resource | Application limit |
| --- | --- |
| Startup and handler deadline | 2 seconds by default in Worker mode |
| Guest module and memory | 4 MiB module, at most 256 declared pages (16 MiB). The sample uses a fixed allocator. |
| Commands | 128 per handler, 1 MiB total payload per turn |
| Incoming events | 1 MiB each, 128 queued events and 4 MiB of queued data |
| DOM | 1,024 live handles across modules, 16 KiB per UI string |
| Text and state | 4,096 UTF-8 bytes per owned `event_text` copy, state value or notebook slot |
| HTTP and files | 1 MiB responses and selected files. HTTP has at most 32 starts per ten seconds. The async service pool allows 16 outstanding operations. |
| Recording | 10 seconds or 1 MiB of WebM output, subject to codec availability |

Per-service limits in the API guides apply in addition to these budgets.
A large event can be forwarded in one turn without allocating a guest
string. Passing a limit in the host does not guarantee space in the guest
allocator. The wire protocol uses scalar calls and copies. It is unsuitable
for bulk video streaming or unbounded messages.

## Chromium verification

With Node, Playwright and its Chromium installed, run after the notebook
build above. Make Playwright available on Node's module search path.

```sh
web=crates/memobits-runner/web/platform
python3 "$web/builder_test.py"
python3 "$web/build.py" "$web/probe" target/web-probe
node "$web/verify.cjs" target/web-platform target/web-probe
node "$web/shell.cjs" target/web-platform
xvfb-run -a node "$web/notifications.cjs" target/web-platform
```

The last command runs the [native notification checks](notifications.cjs)
with a virtual display on Linux. On a desktop with a display, omit
`xvfb-run -a`. The [shell suite](shell.cjs) checks manifest icons, Chromium's
installability diagnostics, cross-origin redirects, note size limits,
independent persistence and a narrow viewport. The [main driver](verify.cjs)
runs the capability suites and edits the notebook while offline.

Run in a disposable browser profile. The tests use loopback servers,
software graphics, simulated media devices and test permissions. They do
not establish performance on a physical GPU, actual camera quality,
OS notification delivery or installability on every device.

### Verified artifacts

The local acceptance run used Playwright 1.66.1 and Chromium 161.0.8219.4.
These digests identify the tested builds. Regenerate the descriptor after
changing the guest.

| Guest | Wasm bytes | SHA-256 |
| --- | ---: | --- |
| Notebook | 27,496 | `8814eaada9bc04abbb88e558dadfe9073188c72565e825863348c213b8c002d9` |
| Integration probe | 27,168 | `a88c95b81283c8d12561832133893fada2e19fbf612a8313f8604f8c8ece3cfd` |

The notebook ran offline after its initial load. Saving, editing, deleting
and restoring records were tested through the Worker. Direct page startup
used the same descriptor. The probe ran its full interaction in both modes,
including repeated owned Unicode strings and a 5,001-byte binary round trip
checked byte by byte. Using a canvas in place of a storage key produced
compiler diagnostic `TE002`.

The adversarial fixtures in [security.cjs](security.cjs) cover guest traps,
a non-returning handler, cancellation, wrong signatures, unbounded and
oversized memory, malformed string staging, incomplete commands and queue
limits. The timing output compares repeated reads of the same three bytes
through 30,000 single-byte calls and 10,000 packed calls per iteration.
It measures callback overhead only. It does not measure whole-application
throughput. No timing threshold determines acceptance.
