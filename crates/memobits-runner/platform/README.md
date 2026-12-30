# Event applications for native and browser hosts

Build application logic in Memobits. Each host calls `main() -> i32` with
kind 0 at startup and once for each subsequent event on the same instance.
A synchronous import only stages a command. Return to the host to let it
run the batch, then check the kind, request ID and status before reading a
completion. A command rejected during dispatch produces kind 3. Most
completions use kind 2. Timers use kind 50. Keep IDs unique while work is
outstanding. A guest result ends a native session only when it matches
`stopOnResult` or the guest requests shutdown. A browser session lives
until closed, aborted or failed.

## Run the examples

Use Python 3, stable Rust and Node with Playwright and Chromium installed.
Install both Chromium and Chromium Headless Shell for the Playwright
version used by Node. The bulletin suite selects the full Chromium channel
because Headless Shell exposes SyncManager but rejects registration.
Run these commands in the workspace root on Linux. Use a fresh output path.
The verification driver uses isolated temporary directories, loopback servers
and a trusted fixed Python subprocess. Its two-engine checks require the
default build.

```sh
platform=crates/memobits-runner/platform
web=crates/memobits-runner/web/platform
cargo build --locked -p memobits-cli --bin mb -p memobits-runner --bin mb-runtime --example web_descriptor
python3 "$platform/verify.py"
```

To serve the dashboard, first build the private server and the public site.

```sh
work=$(mktemp -d)
python3 "$platform/build.py" "$platform/backend" "$work/server.wasm"
python3 "$web/build.py" "$platform/dashboard" "$work/site"
python3 -m http.server --bind 127.0.0.1 --directory "$work/site" 8140
```

From a second terminal in the workspace root, set `work` to the same
absolute directory. Start the server with its [private policy](backend/policy.json).

```sh
policy="$PWD/crates/memobits-runner/platform/backend/policy.json"
runtime="$PWD/target/debug/mb-runtime"
(cd "$work" && "$runtime" platform server.wasm --policy "$policy")
```

Open [the dashboard](http://127.0.0.1:8140/) and click **Refresh stock**.
The backend serves one request on port 8141, creates `inventory.sqlite`
in its working directory and exits. Reload the page to see the IndexedDB
snapshot. Refresh again with the server stopped to see the failure path.
Restart the server for another request. Only the generated site is public.
The native locator uses the same stem as the Wasm file. Give the private
policy a different filename and keep it outside every served directory.

The [CSV replay](csv-check.cjs) drives the compiled guest at precise
split positions and checks pulls, closing, row limits and read counts.
The loopback suite separately runs real transfers, including malformed
input, partial records and missing stream permissions. The guest reads
the event length once per turn. See the [native measurements](../../../docs/compiler/refactor/README.md#host-transfers)
for the loopback timings on both engines.

## What runs where

| Guest | Host | Behavior covered by [verification](verify.py) |
| --- | --- | --- |
| [Inventory](inventory/src/main.mb) | Both | Timer, binary HTTP, storage round trip, two little-endian counts summing to 42 |
| [CSV](csv/src/main.mb) | Both | HTTP stream, 160,000 LF-terminated pairs of unsigned decimal fields, invalid field and incomplete record |
| [Packed reads](fixtures/wire-word/src/main.mb) | Both | Read a binary response at each offset and check little-endian tails and invalid offsets |
| [Files](files/src/main.mb) | Native | List, metadata, seek, 64 KiB binary copy, refusal to overwrite or use a denied directory |
| [Process](process/src/main.mb) | Native Unix | Pipe input to a fixed command, forward stdout into a newly created file and inspect exit status |
| [Ledger](ledger/src/main.mb) | Native | Bound SQLite statements, missing statement denial, system info, temporary file, lock and cleanup |
| [Backend](backend/src/main.mb) and [dashboard](dashboard/src/main.mb) | Native server and browser client | Single GET, SQLite persistence, exact CORS origin, browser cache and server outage |
| [Echo](echo/src/main.mb) and [messages](messages/src/main.mb) | Native server and browser client | One UTF-8 WebSocket message over loopback |
| [Viewer](viewer/src/main.mb) | Browser | Pick a large file, read at most 4096 bytes, preview up to three complete LF-terminated rows |
| [Cabinet](cabinet/src/main.mb) | Browser | Edit, save, back up, reopen, download, delete and recover a short private document |
| [Bulletin](bulletin/src/main.mb) | Browser | Schedule a local background refresh, inspect and clear its cache, read a locally injected push event and request persistent storage |
| [Device diagnostics](../web/platform/advanced-hardware/README.md) | Browser | Simulated location, unavailable gamepad and missing handle rejection |
| [Studio](studio/src/main.mb) | Browser | Scoped HTML, CSS, SVG, Canvas, Web Audio effect, VP8 key frame and local WebRTC channel |

[Browser checks](verify.cjs) hash each portable module independently in
page and Worker runs. The native runner loads the same file with an
operator-supplied policy. The test substitutes absolute endpoint URLs and
a private database path. Host storage is separate. The CSV parser counts
records without materializing them or parsing quoted fields. The fixtures
serve known local data and use a known final count as the native stop value.
Choose an explicit end event for general inputs, including empty files.

The notice board test uses Chromium DevTools to deliver an event locally.
It never subscribes to a public push service. The OS may suppress a
notification, and the browser decides when to execute background work.
Use the [deployment requirements](../web/platform/advanced.md) for
authentication, push registration and remote WebRTC signalling.

## Portable artifact evidence

The [cross-host driver](verify.py) builds each portable guest once, runs
it on Wasmi and Wasmtime and passes its SHA-256 to the [Chromium check](verify.cjs)
for page and Worker execution. The digest covers the guest bytes. Rebuild
the descriptor whenever the module changes. See the [local acceptance
record](../../../docs/development/README.md#local-acceptance-record) for
the typed inventory and UI digests. Older [Phase 3 measurements](../../../docs/compiler/refactor/README.md#host-transfers)
refer to the source revision used in that experiment.

| Guest | Expected result across the four executions |
| --- | --- |
| Inventory | 42 for the sample, −1 for network denial. The [installation checks](../../../benchmarks/development/verify/README.md) also exercise empty, short, reserved and missing inputs. |
| CSV | 160000 for 1,120,000 bytes, −2 for a malformed field, −3 for an incomplete record |

## API boundaries

- [Native modules](sdk/native.mb) cover directories, files, processes,
  system queries, SQL statements, HTTP cancellation and shutdown. Use
  [sockets](sdk/sockets.mb) for loopback TCP, UDP, HTTP and WebSocket services.
  These handles select host resources by ID. Forging an ID confers no grant.
- The [native host contract](../../../docs/agents/native-platform-host.md),
  [network protocol](../src/platform/net/PROTOCOL.md) and
  [storage protocol](../src/platform/STORAGE.md) specify limits and trust.
  Grant only dedicated directories. Keep programs, policies, databases and
  program dependencies outside guest-writable directories. Loopback services
  can receive requests from other local clients. CORS controls response
  visibility in browsers and provides no authentication.
- [Browser services](../web/platform/README.md) run behind the page broker.
  Use the Worker for guest isolation. Browser policy is public. Keep secrets
  in the trusted server or host. Browser permissions, secure contexts and
  hardware availability still apply.
- [Audio voices](../web/platform/audio.mb) require the `audio` grant. Play
  after a user interaction. Choose sine, triangle or square, 40–8000 Hz,
  20–5000 ms and gain 1–100 thousandths. A session permits eight voices and
  32 starts per second. End or stop gives one kind 2 completion per voice.
  A blocked resume times out. Closing disconnects nodes and closes the
  context. These checks cannot establish physical speaker output.
- [Wire imports](../web/platform/imports.toml) use scalar values. Forwarding
  an event copies an authorized slice inside the host, preserving text or
  binary mode and counting against the byte budget. No host retains a guest
  memory reference. Use [services](../web/platform/services.mb) for shared
  HTTP and key/value commands. Keep requests within the smaller host budget.
  The native host resets fuel for each turn. A Worker deadline applies to
  each browser turn. Neither limits whole-process memory or undoes prior I/O.
- The ordinary `run` command retains its original grants. This event
  contract is for standalone Core modules. It adds no Core dependency,
  Component adapter, direct DOM import or general-purpose JavaScript execution.

## Lifecycle evidence matrix

Run each command separately at the repository root. The last row uses
the default-feature binaries and Chromium setup from **Run the examples**.
The rows describe assertions to verify, not recorded execution results.

| Command | Evidence to retain |
| --- | --- |
| `cargo test --locked -p memobits-runner --lib platform::` | Broker denial kind 3, status 1 and request ID, timer rotation, network cancellation, HTTP timeout, stream EOF and pressure, file locks, child reaping and SQL rollback |
| `cargo test --locked -p memobits-runner --test platform` | Wasmi and Wasmtime executable checks for grant denial, turn and fuel limits, queue overflow, idle deadline, unfinished batch and final shutdown |
| `cargo test --locked -p memobits-runner --no-default-features --test platform` | Interpreter-only executable with the same assertions |
| `cargo test --locked -p memobits-runner --test standalone` | Standalone host and locator checks |
| `cargo test --locked -p memobits-cli --test host_selection --test wit_hosts --test http_host --test custom_host` | Explicit host grants, imports and signature checks |
| `python3 crates/memobits-runner/platform/verify.py` | Native engine results, Core SHA-256, Chromium version, page and Worker turn results, dashboard denial and session cleanup |

The [native HTTP tests](../src/platform/net.rs) hold a real request open
through cancellation and shutdown. A disconnected channel proves there
is no remaining sender. A second case fills the channel before opening a
stream and checks that closing it leaves only the preloaded event. These
checks cover cancellation before delivery. They cannot retract a request
already received by the server or a completion already in the queue.

The [cross-host driver](verify.py) checks a denied inventory fetch against a
loopback request marker and a separate empty native database. The
[Chromium harness](verify.cjs) checks no stock request on denied refresh,
unchanged dashboard text, zero queued events and zero broker handles after
close. The counters do not measure browser heap, pending GPU work or physical
devices. Empty input uses the packed-word guest on all four hosts. An empty
CSV returns zero, also the startup result, so [controlled replay](csv-check.cjs)
checks it without a native stop condition.

For an offline stock chart sharing the portable decoder, see
[Stock by aisle](../../../docs/development/application.md) and its
[public policy](stock-ui/policy.json). The separate
[host matrix](../../../docs/development/hosts.md) lists provider boundaries.
