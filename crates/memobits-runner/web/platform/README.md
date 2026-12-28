# Memobits Web applications

Write application behavior and UI in Memobits. Declare the browser services
that the application is allowed to use in a JSON file. The SDK supplies the
HTML shell, JavaScript runtime, Worker and optional offline support. Application
authors do not need to write JavaScript or HTML.

## Start with the notebook

With the [installed Web SDK](build.md#installed-tools) and Python 3.8 or
newer, start in a fresh directory.

```sh
mb init --web notebook
mb build --web --project notebook --output site
mb serve site
```

Open the `notebook` directory in the editor. Choose new output directories
for each build. Serve only the generated application directory on a
dedicated origin.

The builder copies into a temporary sibling and renames the complete
distribution into place. Use a new or empty directory with one writer.
A failed copy leaves the destination untouched. Symlinks and nonempty
destinations are refused. The builder does not provide crash recovery.

Alternatively, run these commands in the workspace root with Python 3
and a Rust toolchain.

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

A missing key opens an empty editor. A denied or failed read, or a stored
note over 4,096 UTF-8 bytes, leaves that slot disabled to protect its data.
Correct the policy or stored value and reload to try again. Failed saves and
deletions keep the draft in the editor for a manual retry. Reloading
discards unsaved edits.

The template also lives in [example](example) in a source checkout.
Edit [src/main.mb](example/src/main.mb) and [policy.json](example/policy.json).
Build that directory with the same command and a fresh output path.
See the [builder](build.md) for inputs, generated files and offline updates.

For the same Core artifact running on native and browser hosts, see the
[portable inventory and CSV projects](../../platform/README.md). That suite
also provides a [file manager](../../platform/cabinet/src/main.mb) and a
[Web Audio and video example](../../platform/studio/src/main.mb). For
permission and hardware checks see [advanced diagnostics](advanced-hardware/README.md).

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

For a larger application, start with one operation and its completion path.

* [Stream example](stream-example/src/main.mb) processes a response incrementally.
* [GPU example](gpu-example/src/main.mb) uses programs from [trusted policy](gpu-example/policy.json).
* [Hardware checks](hardware/README.md) exercise browser permissions and device output.

Use the dedicated modules for operations outside the typed subset. They
also expose integer IDs, options and raw event tags. Declaring an ID in a
guest never grants authority over the associated resource.

See [Advanced browser services](advanced.md) for optional browser capabilities,
policy, job workers and verification.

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
| Pull-based transfer and chunked storage | [services](services.mb) | [Streams](services.md) · [tests](streams.cjs) |
| Custom GLSL and WGSL pipelines and compute | [gpu](gpu.mb) | [GPU](gpu.md) · [tests](gpu.cjs) |
| Streamed playback and recording | [graphics](graphics.mb) | [Media](graphics.md) · [tests](media.cjs) |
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
  requires an available adapter. The basic graphics module uses
  fixed shaders. The GPU module also accepts programs approved by the
  application publisher in policy. Review source, resource use and loop bounds
  before distribution. The Worker deadline cannot preempt submitted GPU work.
  See the [WebGPU security considerations](https://www.w3.org/TR/webgpu/#security-considerations).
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
| Guest module and memory | 4 MiB module, 256 declared pages (16 MiB) by default. The sample uses a fixed allocator. |
| Commands | 128 per handler, 1 MiB total payload per turn by default |
| Incoming events | 1 MiB each, 128 queued events and 4 MiB of queued data by default |
| DOM | 1,024 live handles by default across modules, 16 KiB per UI string |
| Text and state | 4,096 UTF-8 bytes per owned `event_text` copy, state value or notebook slot |
| Single-message HTTP and files | 1 MiB responses and selected files. HTTP has at most 32 starts per ten seconds. The async service pool allows 16 outstanding operations. |
| Single-message recording | 10 seconds or 1 MiB of WebM output, subject to codec availability |
| Stream transfer | Up to 64 KiB per piece. Each transfer needs its service grant and the streams grant. |
| Stream recording | Up to one hour per session with 64 KiB pieces and a 1 MiB queue. Requires recording and recording.stream. |
| GPU module | Four surfaces, 64 handles and 64 MiB of tracked allocations by default. Readbacks are limited to 1 MiB. |

See [policy ceilings](advanced.md#budgets-and-isolation) for optional budget changes.
Per-service limits in the API guides apply in addition to these budgets.
A large event can be forwarded in one turn without allocating a guest
string. Passing a limit in the host does not guarantee space in the guest
allocator. Binary events are copied once into queue-owned storage.
The application Worker transfers private buffers in both directions.
See [buffer ownership](transport.md#buffer-ownership). Use the stream
operations for large transfers. Unbounded messages are rejected. Keep
decoded video frames inside browser media surfaces where possible.

## Chromium verification

With Node, Playwright and its Chromium installed, run after the notebook
build above. Make Playwright available on Node's module search path.

```sh
web=crates/memobits-runner/web/platform
python3 "$web/builder_test.py"
python3 "$web/build.py" "$web/probe" target/web-probe
node "$web/verify.cjs" target/web-platform target/web-probe
node "$web/shell.cjs" target/web-platform
node "$web/check-advanced.cjs"
node --test "$web/command-buffer.cjs"
node "$web/platform-regression.cjs"
node "$web/advanced-audit.cjs"
python3 "$web/build.py" "$web/advanced-example" target/web-advanced
node "$web/check-generated.cjs" target/web-advanced
xvfb-run -a node "$web/notifications.cjs" target/web-platform
```

The [command buffer tests](command-buffer.cjs) exercise quota boundaries,
mixed writes and isolation across turns. The platform regression suite
includes [Worker ownership checks](transfer.cjs) for detachment, abort,
queue overflow, reused handles and Wasm memory growth.

The last command runs the [native notification checks](notifications.cjs)
with a virtual display on Linux. On a desktop with a display, omit
`xvfb-run -a`. The [shell suite](shell.cjs) checks manifest icons, Chromium's
installability diagnostics, cross-origin redirects, note size limits,
independent persistence and a narrow viewport. The [main driver](verify.cjs)
runs the capability suites and edits the notebook while offline.
Its [notebook probe](notebook.cjs) runs in page and Worker modes. It grants
only keys 1 and 3 in a private policy copy, seeds boundary and oversized
values, closes during a write and injects individual request failures.
The shell suite also aborts save and delete transactions and retries them.

Build each additional project into a fresh directory, then run the suites
one at a time. The large test serves a generated response on loopback.
Without the environment variable the guest reads its small packaged fixture.

```sh
python3 "$web/build.py" "$web/stream-example" target/web-stream
python3 "$web/build.py" "$web/gpu-example" target/web-gpu
python3 "$web/build.py" "$web/hardware" target/web-hardware
MEMOBITS_LARGE_STREAM=1 node "$web/streams.cjs" target/web-stream
node "$web/gpu.cjs" target/web-gpu
node "$web/media.cjs" target/web-hardware
xvfb-run -a node "$web/hardware/test.cjs" target/web-hardware
```

For a manual device check, serve the hardware directory alone using
`python3 -m http.server 8001 --bind 127.0.0.1 --directory target/web-hardware`.
Open [the local diagnostics](http://127.0.0.1:8001/) on that computer.
Follow the [device checklist](hardware/README.md). Do not use fake-device or
software-rendering flags for a physical test.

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
| Notebook | 21,851 | `db1d64e1a28f95307ffab411429e2eb43006755d58d221025253c367aa56561a` |
| Integration probe | 26,608 | `1a884d21e0b17c480c71ae2dd4f5d25059cb067191f5bdf21c3fe2fc8c51068d` |
| Stream reader | 5,558 | `03302da1b8a16facb85ea55258e855be08f4922c11cf8f0010e20ae6ce975528` |
| GPU | 10,146 | `7b67325ed81a124cdc6606c41c59d32bc46003d9c74aa529653d8e921579ae24` |
| Hardware diagnostics | 18,696 | `36e13b7901b905927fe47e15c4c10d39fae8eabe9aaffe3bbb7b2c7091d2b60f` |
| Private files and jobs | 10,226 | `e43e4a00df9f92a3a6267e9f620dc2b8e525ef28f7bfbf099a565149b363f6eb` |
| Counting job | 166 | `e8042cc1e369ecaae6692cce5cc3930aec607e9f717e949ba565921ce2cd1199` |
| Advanced diagnostics | 13,957 | `0be96003d7a18599157652dfe23272d90e39f194c6b3b63fa9c0a1eeacaa0754` |

The stream guest received 104,857,600 bytes through its Worker in chunks of
at most 65,536 bytes. Its Wasm module declares 17 initial and maximum pages
(1,114,112 bytes). The guest checks the first and last byte of each nonempty
piece. The broker test checks every byte separately. The test server generates
the response incrementally. Neither the page nor the Worker needs a guest
allocation the size of that response. Browser and network memory were not
profiled. In one local run the Worker received 1,634 binary events including
EOF and completed in 418 ms from the test timer start to completion.
This loopback timing varies with scheduling, chunk boundaries and hardware.
It is not a network throughput guarantee. The save test uses a real origin-private writable file with a
substituted picker. The upload endpoint is a loopback test server.

The [GPU test](gpu.cjs) samples the center pixel of visible WebGL2 and
WebGPU canvas screenshots. It also checks indexed drawing, bindings, resource
release and a compute result of 42. Chromium uses SwiftShader for both ANGLE
and Dawn through Vulkan. Selecting only the ANGLE backend caused the Dawn
connection to drop during submission in this environment. These test flags
are for a disposable browser profile. Do not require them in deployments.

The media tests record simulated camera and microphone input for over ten
seconds, validate acknowledgements and play the assembled WebM stream.
[Hardware diagnostics](hardware/README.md) use a headed temporary Chromium
profile for notification checks. Check the actual devices separately.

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
