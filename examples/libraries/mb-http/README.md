# mb-http

A portable Memobits source library for routing and validating HTTP requests.
The separate `http_host` module adapts the native event protocol.

## Build and test

From the repository root, with `mb` and `mb-runtime` built:

    mb test --project examples/libraries/mb-http/project.toml
    work=$(mktemp -d)
    python3 examples/libraries/mb-http/build.py path/to/application "$work/app.wasm"

The build script stages platform imports, the adapter and application sources
in a temporary directory. It resolves dependency paths relative to the
application manifest. Set `MEMOBITS_MB` to select a compiler. The SDK is discovered under the
compiler directory at `share/memobits/web/platform`, or set `MEMOBITS_SDK`
to its directory explicitly. Repository target binaries also support the
checkout SDK. Use `--check` instead of an output path to validate staging.
`--test` invokes the CLI test runner on the staged project. Native host imports
require custom callbacks, which the CLI test runner cannot register. Test pure
packages directly with `mb test` and test host behavior with a platform session.
The staging script copies flat `src/*.mb` modules and the optional `assets/`
directory. Use a fresh output
path. The runtime requires a private policy granting `native-network` and `timer` and an
`http-listen` numeric loopback route. See the
[native protocol](../../../crates/memobits-runner/src/platform/net/PROTOCOL.md).
Keep policies and databases outside guest-writable directories.

Declare the library in the application manifest, adjusting the path as needed.

    [dependencies.http]
    type = "source"
    path = "../../libraries/mb-http"
    import = []
    memory = "internal"

## Public API

Import `use http;`. `http::Request` contains a method, path, raw query, byte
body, content type and incoming request ID. Method values are `Get`, `Post`,
`Put`, `Patch`, `Delete` and `Other`. `http::parse` accepts the native JSON
envelope and returns an optional request. Applications normally receive an
already parsed request from the adapter.

`http::route(method, pattern, handler)` constructs a route. Register literal
routes before parameterized routes such as `/items/:id`. Pass the list and
request by borrow to `http::dispatch`. A positive handler number selects the
application handler, while -404 and -405 indicate missing path and wrong
method. `http::match_route` returns the first captured segment. Segments are
not percent-decoded. `http::query_value` returns a raw value and
`http::form_value` decodes percent escapes and plus signs, rejecting invalid
UTF-8 and malformed escapes. These functions choose the first matching key.
Validate application-specific fields before changing persistent state.

Run a list of typed policies before dispatch. Policies run in order and
stop at the first rejection. For example, with `use http::Policy;` and
`use http::Decision;` in scope, construct
`[Policy::RequestId, Policy::BodyLimit(4096), Policy::KnownMethod]`
as a `List<Policy>` and pass it by borrow to
`http::run_policies(request, policies.borrow())`. Match
`Decision::Continue(context)` or `Decision::Reject(status)`.
The context contains a numeric `request_id`. Positive decimal IDs through
2147483647 can be passed to `http_host::respond` to emit the response
header. Missing, invalid, zero and out-of-range IDs produce zero, which
suppresses the header. Without `RequestId`, the context ID is zero.

`Policy::ContentType(value)` compares the entire content type.
`Policy::MediaType(value)` compares the part before the first semicolon
exactly, allowing parameters. `Policy::Validate(valid)` rejects false
application checks with 400. Body limits reject with 413, and unknown
methods reject with 400. Run application validation before any state
mutation. `http::decision_status` extracts the status when context is
unneeded. Catalog, stock-service and board use these policies before
explicit route dispatch.

Existing callers can continue using `http::middleware(request, limit)`,
which checks the body limit and known method. To migrate, construct the
corresponding policy list and use `decision_status` or match the decision
to retain the context. Construct responses with
`http::text`, `http::html`, `http::json` or `http::css`, each taking a
status and borrowed body. `http::code` maps statuses to numeric codes.
`http::escape_html` escapes text and quoted attribute values. It does not
validate URLs or escape JavaScript or CSS contexts. Escape each untrusted
value before interpolation.

## Native event adapter

The build script makes `use http_host;` available. In a fresh dedicated
session, call `http_host::start(route)` on startup. On subsequent turns,
match `http_host::poll()` against `Idle`, `Ready(handle, request)`,
`Failed(status)` and `Closed`. A ready request must be answered exactly once
with a complete response, a single SSE frame, or a bounded stream. Use
`http_host::respond(handle, response.borrow(), request_id)`,
`http_host::respond_binary(handle, status, bytes.borrow(), request_id)`,
or the streaming operations below.
A positive request ID is emitted as the response header. Call
`http_host::stop()` to release the listener. Host shutdown is separate.

Applications using asynchronous SQL must inspect their own completion IDs
before calling `poll`. Reserve positive multiples of four for application
commands, for example `handle * 4` for a SQL request. On completion recover
the handle with division by four and call `respond`. Inspect event kind and
status before consuming a completion. This preserves the handle across turns
without exposing wire IDs to business handlers.

The adapter accepts one request at a time, polling with a 10 ms timer after
a would-block result. A started stream can outlive its turn and allow another
request to be accepted. It requires listener handle 1 in a fresh host session.
The native request envelope must fit 65,536 serialized bytes, including JSON
expansion of byte arrays. Exceeding that limit closes the connection on the
native read path, so the guest cannot send a response. Once delivered, the
adapter caps the envelope copy at 16 KiB and responds with 413 for larger
envelopes and 400 for malformed envelopes. Responses
are subject to the host's 64 KiB command limit. Failed read and response
completions release the request and rearm acceptance, returning Idle. Other
failures can return Failed(status) for application recovery. The native host controls
socket timeouts, authorization and connection closure. The adapter does not
support TLS, chunked requests, pipelining, WebSocket or
arbitrary response headers. Use a trusted reverse proxy for production TLS
and authentication. CORS is configured in the host policy and provides no
authentication.

Storage belongs in a separate repository adapter using the native SQLite
capability and operator-defined parameterized statements. The portable
library does not request storage or network grants.

## Native SQL and events

Import `http_sql` and `http_sql::Value`. Construct a `List<Value>` with
`Value::Null`, `Value::Bool`, `Value::Int` or `Value::Text` values. Call
`http_sql::query(token, statement_id, params.borrow())`. Tokens must be
positive multiples of four and unique while outstanding. The range
1,000,000,004–1,200,000,003 is reserved for stream tickets and rejected for SQL.
A false return means no command was sent. Call `http_stream::poll()`, then
`http_sql::poll()`, then `http_host::poll()` on each turn. Both adapters
also recognize broker denials as failures.
Match `Completion::Changed(token, count)`, `Completion::Rows(token, json)`,
`Completion::Error(token, status)`, or `Completion::Unrelated`. The last
case leaves the event for the HTTP adapter. Rows contain the native
`{"columns":[...],"rows":[...]}` JSON. Results over 16 KiB return error 4.

Grant `storage` and define the database path, namespace, keys and approved
statements in the trusted policy. Statement IDs select SQL with bound
parameters. Each invocation is a SQLite transaction, which rolls back on
failure. The host does not offer a transaction spanning multiple invocations.
Statements have database-wide authority. Review them as trusted configuration.
See [storage protocol](../../../crates/memobits-runner/src/platform/STORAGE.md).

`http_host::respond_event(handle, data.borrow(), event_id)` sends one bounded
SSE frame. It rejects CR and LF in data and negative IDs. The host closes the
response after the frame. Browser EventSource can reconnect, but the native
request envelope does not expose Last-Event-ID. Applications cannot resume
from that header through this adapter. This helper has no streaming backpressure.

Poll `http_stream::poll()` first, then `http_sql::poll()`, then
`http_host::poll()` for unrelated events. A would-block result uses a timer,
so grant `timer` as well as `native-network`. On an authorized shutdown,
send the final response and call `http_host::stop()` in the same turn.
Handle `Closed` and `Failed` explicitly. The example applications return
from the guest on closure. See their policies for required grants and routes.

The HTTP library depends on the portable source package at
`crates/memobits-core/portable` in the repository. Keep that package available
at the same relative location when relocating the library.

## Bounded response streaming

Import `http_stream`. Call `http_stream::poll()` before `http_sql::poll()` and `http_host::poll()`
on each host turn. A non-idle stream event belongs to the stream adapter.
`begin(handle, Binary)` and `begin(handle, Sse)` start a chunked response.
After `Started(handle)`, call `http_host::resume()` once to accept another
connection. Send `chunk(handle, bytes.borrow())` and wait for `Wrote(handle)`
before sending another chunk. Alternatively, `chunk_step(handle, step,
bytes.borrow())` accepts a step from 0 through 3 and returns
`WroteStep(handle, step)`. Tags are local correlation data. Call `finish(handle)` and wait for
`Finished(handle)`, or call `cancel(handle)` to close early. A rejected start reports `StartRejected(handle, status)`, and a failed start
reports `StartFailed(handle, status)`. Cancellation reports `Cancelled(handle)`
or `CancelFailed(handle, status)`. Other failed operations report
`Failed(handle, status)`. A false return means the
arguments were rejected locally and no command was sent.
On StartRejected, the request can still receive an ordinary error response,
which rearms acceptance on completion. On StartFailed, cancel the handle and
call `http_host::resume()` to rearm acceptance separately, as in the
[board](../../services/board/src/main.mb).

Each chunk must contain 1–16,384 bytes. The host allows eight concurrent
streams, 256 chunks and 1 MiB per stream, with a ten-second connection lifetime
and a 100 ms write deadline. A failed write may have sent a partial frame.
Cancel or abandon the handle and never retry that frame. The host releases
expired streams during polling. SSE data must be formatted by the application.
EventSource reconnects after a finished burst. Send the current committed
state on each connection to recover missed changes. Last-Event-ID is not
exposed. The API has no arbitrary response headers.

## Input limits

`form_value` rejects an encoded value longer than 4,096 bytes, invalid
escapes and invalid UTF-8. `body_text` returns None for bodies longer than
16,384 bytes or invalid UTF-8. The [native event adapter](#native-event-adapter)
checks the 16 KiB copy limit after the host accepts the serialized envelope
within its 64 KiB transport limit. JSON expansion counts toward both.
