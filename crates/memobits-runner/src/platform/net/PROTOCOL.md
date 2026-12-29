# Trusted native loopback networking

These operations belong to the trusted native host; they do not expand browser
Worker authority. Policy grants must include `native-network`. No guest-supplied
address is accepted. Routes use numeric loopback IP addresses, including IPv6.

```json
{"grants":["native-network"],"nativeNetwork":{"routes":{"1":{"address":"127.0.0.1:0","operations":["tcp-listen","udp-bind","http-listen","ws-listen"],"corsOrigin":"http://127.0.0.1:8080"},"2":{"address":"127.0.0.1:8081","operations":["tcp-connect","udp-send"]}}}}
```

An HTTP listener's optional `corsOrigin` must be one exact HTTP(S) origin. Its
responses include that origin and `Vary: Origin`. Wildcards, custom guest headers,
credentialed CORS, and automatic preflight handling are not supported.

For a WebSocket listener set `wsOrigin` to the exact HTTP(S) origin of
the browser application. The handshake then requires exactly that Origin
header. Without `wsOrigin`, only clients omitting Origin are accepted.
This check cannot authenticate nonbrowser clients.

Arguments are `[requestId,a,b,c,d,e]`; unused arguments are zero. Byte payloads
are at most 65,536 bytes. Completion events have kind 2, the request ID, status,
x/y values, and optional bytes. Status 1 denies authority, 2 rejects malformed
input or wrong handle kind, 3 reports transport failure, 4 reports quota, and
5 means no data/connection yet (retry later). Creation returns a new handle in
`x`; retain it for subsequent calls. Listener and UDP creation return the bound
port in `y`, allowing route port zero in tests. There are at most 32 live handles.

| Opcode | a | b | Result |
|---|---|---|---|
| 1200 | route | 0 | Connect TCP; x=stream |
| 1201 | route | 0 | Listen TCP; x=listener |
| 1202 | listener | 0 | Accept TCP; x=stream |
| 1203 | stream | maximum bytes | Binary bytes; x=count, y=1 on EOF |
| 1204 | stream | 0 | Write payload; x=accepted bytes (may be partial) |
| 1205 | non-WebSocket handle | 0 | Release socket/listener/request |
| 1210 | route | 0 | Bind UDP; x=socket |
| 1211 | socket | destination route | Send datagram; x=count |
| 1212 | socket | maximum bytes | Receive datagram; x=count,y=peer port |
| 1220 | route | 0 | Listen HTTP; x=listener |
| 1221 | listener | 0 | Accept HTTP connection; x=request |
| 1223 | request | 0 | Poll JSON request `{body:[bytes],method,path}` |
| 1222 | request | HTTP status | Respond with payload and close request |
| 1224 | request | 0 | Poll extended JSON request `{body:[bytes],contentType,method,path,requestId}` |
| 1225 | request | HTTP status | Respond and close, with c=content kind, d=numeric request ID |
| 1230 | route | 0 | Listen WebSocket; x=listener |
| 1231 | listener | 0 | Accept/handshake WebSocket; x=socket |
| 1232 | socket | 0 | Receive frame: kind31 message or kind32 close, x=handle |
| 1233 | socket | 0 | Send payload using command binary flag |
| 1234 | WebSocket socket/listener | 0 | Release resource |

Route operation strings are `tcp-connect`, `tcp-listen`, `udp-bind`, `udp-send`,
`http-listen`, and `ws-listen`. Routes must authorize the specific operation.
HTTP requests are limited to 32 headers and 64 KiB total; content-length framing
is supported; transfer-encoding and duplicate content-length are rejected. This
small server handles one response per connection, without pipelining or TLS.

Extended request headers are limited to `Content-Type` and `X-Request-Id`,
matched case-insensitively. Each is at most 256 UTF-8 bytes. Duplicates are
rejected and absent values become empty strings. The JSON envelope must fit
65,536 bytes. This limit applies to the serialized envelope, including decimal
byte values and JSON punctuation, so a body smaller than 65,536 bytes can
exceed it. A fatal extended read returns an error status and closes its request
without an HTTP response. This includes status 4 for a raw request or serialized
envelope exceeding the native limit. A guest can send its own bounded HTTP 413
only after the envelope has been delivered successfully and its own size check
rejects the request. Extended requests expire
ten seconds after acceptance and are released on host polling or the next read.
Legacy 1223 and 1222 retain their original formats.

For 1225 the full arguments are `[id,request,status,kind,requestId,0]`.
Kinds 1–6 select UTF-8 plain text, HTML, JSON, CSS, binary octets, and UTF-8
event-stream respectively. The response payload is raw bytes. Text kinds require
valid UTF-8. A positive numeric request ID is returned as `X-Request-Id`.
Invalid status, kind, ID or payload leaves the request available for a corrected
response. No guest-defined response headers are accepted. Event-stream is a
bounded complete response, with no incremental streaming or keep-alive.

Browser opcodes 101/102/103 also open/send/close a native WebSocket client. They
require `websocket`, an exact `sockets` endpoint and matching HTTP `origins` entry.
For this native adapter only numeric loopback `ws:` endpoints are accepted.
The request ID is the socket handle for these three commands. `Network::poll`
returns kind31 messages and kind32 closure events automatically for these clients.
Opening emits kind30 before any message or close event for that client.
Client close before delivery of kind30 is rejected. Explicit client IDs do not
advance the automatic socket handle allocator. Only accepted server sockets
use explicit receive (1232). Client handles reject it with status 2 so the
automatic reader handles every incoming message and close.

Connect and WebSocket handshake I/O has a 100 ms socket timeout; regular reads,
accepts and writes are nonblocking. A successful WebSocket send may be buffered
up to 128 KiB and is flushed by subsequent socket polling. Guests must continue
polling. Closing releases the transport immediately; it does not wait for a
WebSocket close handshake. Dropping the host releases every handle. WebSocket
messages and frames are capped at 64 KiB. HTTP writes use a 100 ms timeout.

The loopback unit tests in `sockets.rs` exercise TCP and UDP round trips, exact
CORS HTTP responses, actual WebSocket client/server handshakes and messages,
authority denial, wrong-kind handles, and closure cleanup.

## HTTP and streaming

Opcode100 preserves browser arguments `[requestId,methodIndex,endpointId,
timeoutMs,responseBinary,0]`. Methods are GET, POST, PUT, PATCH, DELETE in that
order. `network`, an exact `endpoints` URL, matching `origins`, and an entry in
`httpMethods` are required (GET is the default). Redirects and proxy environment
variables are disabled. Credentials are never inferred from the process.
`httpHeaders` may supply trusted headers per endpoint ID, including Authorization;
guests cannot change them. Framing/routing headers cannot be supplied.

HTTP task responses are limited to 1 MiB, 16 pending tasks, 32 starts per ten
seconds, and a timeout of 1–30,000 ms. Errors return completion status3; quota
errors status4. TLS uses normal certificate verification. Optional `tlsRoots`
is an array of at most four PEM certificates supplied by the trusted policy;
it adds roots without disabling hostname or chain verification.

Streaming additionally requires `streams`:

- 120: `[id,endpoint,timeoutMs,0,0,0]` opens a GET response; completion x=id.
- 121: `[requestId,streamId,maxBytes,0,0,0]` pulls 1–65,536 bytes; x=1 means EOF.
- 122: `[streamId,0,0,0,0,0]` closes/aborts the stream without a completion event.
- 124: `[requestId,endpoint,chunkIndex,0,0,0]` POSTs a binary chunk with the
  `X-Memobits-Chunk` header. The endpoint must explicitly allow POST.
- 1290: `[requestId,targetRequestOrStreamId,0,0,0,0]` cancels an HTTP operation;
  its own completion reports success. This opcode is native-only.

Stream reads have a ten-second timeout, and each stream has a 64 MiB cumulative
limit. One pull per stream may be outstanding. Stream close only affects tasks belonging to the stream. Cancellation aborts and joins
matching tasks before releasing the handle for reuse. Completion publication is
synchronized with request-ID release. Shutdown aborts all tasks, drops responses,
and shuts the async runtime down with a 200 ms bound. Queue backpressure waits
asynchronously and remains cancellable.

## Bounded HTTP response streams

1226 takes [ticket,requestHandle,kind,0,0,0] and starts a chunked 200 response.
Kind 5 is binary and 6 is UTF-8 event-stream. The configured CORS header is
preserved. 1227 takes [ticket,handle,0,0,0,0] and a nonempty binary payload.
1228 takes the same arguments with no payload and writes the terminating chunk.
Each command acknowledges completion before the guest sends another chunk.
A maximum of eight streams may be open. Each permits 256 chunks of at most
16 KiB and 1 MiB total. Lifetime is ten seconds from connection acceptance.
Each frame has a 100 ms write deadline. A failed partial write closes the
connection and must never be retried. A guest can close a handle with 1205.
Expired streams are released during host polling. Validation and quota errors
before a write leave the stream available for cancellation. No arbitrary
response headers or origin grants are exposed.
