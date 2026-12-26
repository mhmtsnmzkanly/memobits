# Advanced browser services

Import `advanced` in a Memobits application. Grant each capability separately
in the publisher's policy. Commands run on the page, even when the guest runs
in a Worker. Async operations return kind 2, the request ID and a status.
Kind 3 reports an immediate rejection. Status 1 means denied, 2 invalid,
3 failed, 4 limited and 5 missing. Check status before reading the payload.
Keep request IDs unique until completion. Browser permissions and user
activation can still deny an operation.

The [file and job example](advanced-example/src/main.mb) demonstrates an
approved private file and a command-free parallel job. Build it with
`python3 crates/memobits-runner/web/platform/build.py crates/memobits-runner/web/platform/advanced-example NEW_OUTPUT`.
Run `node crates/memobits-runner/web/platform/check-generated.cjs NEW_OUTPUT`
with Playwright and Chromium installed. The [broker checks](advanced.cjs)
exercise local HTTP, OPFS, safe HTML, CSS, SVG, VP8 encoding and local
WebRTC. The same runner checks simulated geolocation and WebAuthn registration
and authentication with a Chromium virtual authenticator. The [simulated device checks](devices.cjs) cover gamepad values, serial cancellation, USB transfers and Bluetooth reads. Run them with `node crates/memobits-runner/web/platform/check-advanced.cjs`.

Run `node crates/memobits-runner/web/platform/advanced-audit.cjs` for the
local signalling, credential routing, simulated device cleanup and job
lifecycle checks. Run `node crates/memobits-runner/web/platform/platform-regression.cjs`
for terminal ordering, capture rollback, ordered GPU readback, HTTP response
cleanup and exact OPFS text in Chromium. The [physical device checklist](advanced-hardware/README.md)
covers manual tests with real hardware.

## Policy and operations

| Grant | Operations | Limits and requirements |
| --- | --- | --- |
| audio | [voice](audio.mb) play and stop | Up to eight simultaneous effects after user activation. See [limits and example](../../platform/README.md#api-boundaries). |
| advanced.network | request | Route ID selects a publisher URL and GET or POST. The item must occur in `items`. Response and body are at most 4096 bytes. 32 starts per 10 seconds. CORS applies. Redirects are refused. |
| advanced.files | read, write, remove | `advanced.namespace` and `advanced.files` map IDs to safe OPFS names. Each UTF-8 text value is at most 4096 bytes and preserves U+FEFF, including at the start. Browser quota and secure context apply. |
| advanced.location, advanced.gamepad | location, gamepad | Location requires permission. Gamepad returns a bounded JSON snapshot of a connected device. |
| advanced.persistence | persist | Returns granted or denied according to browser storage policy. |
| advanced.html, advanced.css, advanced.svg | html, html_text, css, svg, rectangle, label, release | HTML tag indices follow the list in `advanced.mjs`. CSS properties and values are enumerated there. SVG permits bounded rectangles and accessible labels. Text uses textContent. No markup injection or script execution. |
| advanced.devices | open_device, read_device, read_bluetooth, close_device | Up to four selected devices. Policy specifies filters, serial baud rate, USB interface and IN endpoint, or Bluetooth service and characteristic. Reads are limited to 512 bytes and returned as hex text. Browser chooser and device permissions apply. |
| advanced.webauthn | authenticate, register | Fresh options come from a trusted host route. Returns JSON with base64url credential proof fields. The relying party must verify the challenge, origin, RP ID and signature or attestation. Oversized proofs fail. |
| advanced.codecs | encode_canvas | One VP8 key frame from a canvas of at most 65,536 pixels. Completion contains binary encoded bytes, at most 2048. Codec availability varies. |
| advanced.screen | screen, draw_screen, close_screen | At most two screen streams. Browser chooser and transient activation are required. Close stops tracks. |
| advanced.rtc | rtc_exchange, rtc_echo | Exchange sends a bounded message over a data channel after a trusted signalling callback exchanges SDP. Policy can authorize STUN servers per route. Echo uses local peers without STUN. The remote peer must implement the data channel protocol. |
| advanced.jobs | job | Up to four parallel command-free Wasm workers. Jobs return an i32 as decimal text. Each job has its own bounded instance and deadline. |
| advanced.push | subscribe, unsubscribe, push_message | PWA push requires a configured application server and browser permission. The service worker stores the latest bounded text and shows a notification with a publisher-defined title. |
| advanced.background | refresh, cached, clear_cached | PWA and browser Background Sync support are required. Only publisher-approved same-origin text files may be fetched. Browser scheduling is discretionary. |

The existing `ui`, `canvas`, `gpu.webgpu`, `gpu.webgl`, `storage`,
recording, notification and PWA capabilities remain available. Use
`gpu::texture_rows` with binary wire writes to upload a texture in rows.
Buffers already support offset uploads.

Example network policy fragment

```json
{
  "grants": ["advanced.network"],
  "advanced": {
    "origins": ["https://example.test"],
    "routes": {
      "1": {"url": "https://example.test/items", "method": "GET", "items": [1, 2]}
    }
  }
}
```

For authentication set `auth: true` on the route and provide a
`hostRoutes.credentials` entry for the route ID. The trusted same-origin
endpoint returns JSON with an authorization field. Never put credentials
in policy or public files. `cookies: true` permits same-origin cookies only.
The browser still enforces CORS and cookie restrictions.

For WebAuthn, configure `hostRoutes.register` and
`hostRoutes.authenticate` maps from challenge IDs to same-origin endpoints
returning WebAuthn JSON options. The browser must support the JSON parsing
methods. For WebRTC configure `hostRoutes.rtc` and `advanced.rtc` for
the route ID. The endpoint receives an offer by POST and returns an answer.
These endpoints are application-owned and must implement authentication,
CSRF protection, and appropriate challenge or signalling validation.

Declare jobs as `"jobs": {"1": "count.mb"}` and place the source in
`jobs/count.mb`. Each source is a standalone main using the SDK modules.
The builder emits a separate Wasm and descriptor. Jobs cannot issue host
commands. The default pool runs two jobs, queues eight and times out after
two seconds. Closing the session terminates active workers.

For background refresh set `"pwa": true` and
`"background": {"1": "./news.txt"}`. Place the file in `public/`.
Sync can be delayed or unavailable. Cached data is separate from the
offline application shell.

For push set `"push": {"id": 1, "key": "BASE64URL_PUBLIC_VAPID_KEY", "title": "Updates"}`,
grant `advanced.push`, and configure `hostRoutes.push.1` as a same-origin
subscription registration endpoint. The endpoint receives a POST with the
action and subscription and must return JSON. The server must authenticate
requests and manage subscription secrets. Public delivery requires an external
push service. The [notice board](../../platform/bulletin/src/main.mb)
tests the service worker with a locally injected Chromium event. Unsubscribe explicitly
to remove a persistent subscription. The broker checks the registration
scope and existing application server key before reuse. At most one
subscription change can be in flight. A failed registration rolls back a
newly acquired subscription. The [subscription adapter test](push.cjs)
uses a simulated PushManager, while local message delivery uses the full
Chromium channel and a real service worker.

## Budgets and isolation

`limits.moduleBytes` defaults to 4 MiB and can reach 16 MiB. The event
queue defaults to 128 events and 4 MiB. Set `limits.queueEvents` up to
512 and `limits.queueBytes` up to 16 MiB. Each numeric budget requires a
positive integer. Policy `limits.memoryPages` defaults to 256 and can reach 1024 Wasm pages.
`limits.turnBytes` defaults to 1 MiB and can reach 4 MiB.
`limits.handles` defaults to 1024 and can reach 4096. `limits.gpuBytes` defaults to 64 MiB
and can reach 256 MiB. Individual GPU buffers have a separate
[upload and readback budget](gpu.md). These budgets do not bound browser-internal memory.
Single events and command payloads retain their 1 MiB ceiling. At most
16 advanced async operations are outstanding, including timed-out browser
permission prompts until those prompts settle. A closed session discards
late results and releases acquired resources.

Hardware choosers, WebAuthn, screen capture and background scheduling
depend on browser and OS support. A Worker cannot directly access the DOM
or bypass user activation. Check these capabilities on the target device.
The browser tests use local fixtures and do not establish physical device
compatibility or external service interoperability.
