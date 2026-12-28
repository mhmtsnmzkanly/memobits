# Browser services

Import the SDK module `services` and use `wire` to handle completions. Commands
are asynchronous where browser APIs are asynchronous. A request completion has
kind 2, its request ID, and status 0 success, 1 denied, 2 invalid, 3 failure,
4 limit exceeded, or 5 missing/cancelled. Immediate command rejection produces
kind 3 with the same status. Do not reuse an outstanding request ID. Payloads
are UTF-8 text or bytes. The host bounds each payload to 1 MiB.

## Policy

The host must grant each service separately. `network` permits requests only
to exact URLs in `endpoints`, keyed by integer. `httpMethods` maps each key to
its permitted uppercase methods, defaulting to GET. `origins` lists additional
HTTP(S) origins. The page origin is always permitted. HTTPS is required except
for loopback HTTP. Fetch omits credentials and referrers, rejects redirects,
and obeys browser CORS. Response streams and timeouts are bounded. The broker
permits at most 32 requests per 10 seconds and 16 concurrent operations.

`websocket` permits URLs in `sockets` keyed by integer. WSS is required except
for loopback WS. Origins follow the same policy after mapping WS to HTTP and
WSS to HTTPS. Browser WebSockets may send cookies according to browser cookie
policy. Grant sockets only to trusted servers that validate the Origin header
and authenticate appropriately. Browser WebSockets cannot omit credentials or
supply arbitrary request headers.

`files` enables the browser file picker and reads of user-selected files.
The picker requires browser user activation. Only one picker may be pending. It times out after 30 seconds with status 3. A user cancellation returns status 5. `downloads` permits a download
with a host-selected name from `fileNames`, or download.bin by default.
Files and object URLs are released on close. Selection exposes only the chosen
file, bounded to 1 MiB. `storage` requires `storage: {namespace, keys}`.
Namespaces are restricted to ASCII letters, digits, underscores and hyphens.
Keys are nonnegative integers explicitly listed by the host. IndexedDB is
origin-scoped and persists across page reloads. Other same-origin code can
access the database. Avoid storing secrets in it.

## Commands

| SDK function | Behavior |
| --- | --- |
| request | ID, method (GET 0, POST 1, PUT 2, PATCH 3, DELETE 4), endpoint, timeout 1–30000 ms, response format (text 0, bytes 1), body |
| request_event_bytes | Same request with current event bytes as body |
| socket_open / socket_send / socket_close | Open with ID and endpoint, send text, close by ID |
| socket_send_event | Send current event bytes |
| pick / read_file / release_file | Pick by request ID; completion text is filename, x is file handle, y is size. Read by request ID and handle. Release by handle |
| download / download_event | Download text or current event bytes |
| get / put / remove | Request ID, key, format for get or text for put. Remove takes ID and key |
| put_event | Store current event text under ID and key |
| put_event_bytes | Store current event bytes under ID and key |
| keys | Returns permitted numeric keys in ascending order as little-endian i32 values. x is count. Over 4,096 matches returns status 4 and no keys. IndexedDB reads up to 256 numeric keys per page and excludes chunk keys. |
| batch_begin / batch_word / batch_end | Atomic batch, with records encoded as described below |

Socket events use kind 30 on open, 31 on message, and 32 on close. Close
includes the browser close code in x. The broker closes sockets and aborts
pending operations when stopped. A failed request may already have reached
the remote server.

A batch record consists of one byte action (0 delete, 1 put), a little-endian
i32 key, a little-endian u32 byte length, and the bytes. Deletes require length
zero. All records are validated before a single IndexedDB transaction commits.
A batch is limited to 256 records. The word writer accepts up to three
little-endian bytes per call. Browser storage may fail due to quota or eviction.

HTTP method constants are `Get`, `Post`, `Put`, `Patch`, and `Delete`.
Format constants are `Text` (0) and `Binary` (1). Storage puts and WebSocket
sends use the same selector for the payload. A nonempty payload of the wrong
type is rejected. Empty text and empty binary values are both supported.
`request_buffer`, `put_buffer`, `socket_send_buffer`, and `download_buffer`
accept a borrowed `List<u8>`. The older single-word request helper remains
available for small payloads.

## Bounded streaming

The original commands retain their 1 MiB limit. The streaming commands move at
most 64 KiB per completion. Issue the next operation only after its kind 2
completion succeeds. Kind 3 reports immediate rejection. Use distinct
outstanding request IDs.

| SDK function | Behavior |
| --- | --- |
| stream_open | GET an allowed endpoint, with timeout for opening. Completion x is the stream ID. |
| stream_pull | Request up to count bytes (1–65536). Completion bytes contain the chunk and x is 1 at EOF. |
| stream_close | Abort and release the stream, including pending reads. Always close after EOF. |
| pick_large | Select a file without the legacy size limit. Completion x is handle, y is size, text is name. |
| file_pull | Read a range using a byte offset and count. Completion x is 1 at EOF. Release using release_file. |
| upload_chunk / upload_event | POST one chunk to an explicitly POST-enabled endpoint, with X-Memobits-Chunk set to the index. Completion acknowledges the HTTP response. |
| chunk_put / chunk_put_event | Commit one indexed binary chunk under an allowed storage key. |
| chunk_get | Read one indexed chunk, or status 5 if absent. A stored chunk over 65,536 bytes returns status 3 with no payload on Web. Native SQLite reports its result limit as status 4. |
| chunks_remove | Delete all chunks for the allowed key in one transaction. |

Upload requires a server implementing the chunk protocol. The caller supplies
ordering and any application-level finalization separately. Cross-origin
servers must allow the custom header and content type in CORS preflight.
Each POST consumes the existing request rate budget. Retries can duplicate
server effects. Storage indices range from 0 to 65535. Chunk writes commit
individually and can remain after interruption. Remove chunks explicitly when
abandoning a transfer. Browser quotas and eviction still apply. File offsets
are signed i32 and files larger than the representable range cannot be fully
read with this API. Browser networking controls its own internal buffering.

`save_open` invokes the browser save picker with a host-selected filename.
It requires user activation and browser support for File System Access.
`save_chunk` and `save_event` write up to 64 KiB to the returned handle.
`save_finish` commits and closes it. Use `stream_close` to abort an
unfinished save. Browsers without the save picker report failure. The legacy
download command remains available for small in-memory downloads.

All operations 120–131 also require the `streams` grant alongside their
individual service grant. The host requires a BYOB response reader and fails the open when the browser
does not provide one. Each read supplies a buffer no larger than the requested
chunk size. The guest receives
at most 64 KiB per pull, with no total response length counter. Large file
selection rejects sizes above 2,147,483,647 bytes. Streaming saves require
the browser's File System Access API. The static stream example reads a
small local fixture and checks the first and last byte of each chunk.

The standalone Chromium check uses a real file chooser with a file larger
than 1 MiB, verifies range reads and release, and exercises cancellation and
overlapping pulls. It substitutes an origin-private file handle for the
native save picker to verify actual writable-stream commits. The packaged
Worker example checks chunk boundary bytes. Run the check against the built
stream example with `node streams.cjs STREAM_EXAMPLE_DIST` from this directory.
Set `MEMOBITS_LARGE_STREAM=1` to serve a generated 100 MiB response and
report Worker event count, byte count, maximum chunk size and elapsed time.

The save picker requires active transient user activation at the moment of
the browser call. A Worker round trip or delayed event can lose activation.
The host denies the request when activation is absent or the browser rejects
it for permission reasons. Trigger the operation from a user action and handle
denial. Native picker availability and permissions depend on the browser.
