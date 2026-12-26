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
| keys | Completion bytes contain little-endian i32 keys. x is count |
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
