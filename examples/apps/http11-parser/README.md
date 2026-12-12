# Zero-copy HTTP/1.1 request parser

An interactive HTTP/1.1 request-head parser for the `[host] profile = "cli"`
host. The project is built with `[build] alloc = false`, so the artifact has
no guest allocator and no heap. The parser never copies request bytes: every
method, path, header name and header value is a byte offset into one fixed
`array<u8, 512>` buffer.

- [src/types.mb](src/types.mb): `Method`, `HeaderSpan`, `ByteSpan`,
  `HttpRequest`, the error kinds, and the `HttpError` derived error.
- [src/parser.mb](src/parser.mb): `parse_request`, `header_value`,
  `parse_chunk_size`, and the `test fn` checks.
- [src/main.mb](src/main.mb): the stdin/stdout loop. It reads one request head
  up to a blank line, reads `Content-Length` body bytes, then prints the
  parsed request or the error kind.

## Behavior

- Each request head is read up to its first blank line. Lines may end in LF or
  CRLF. A request that has a `Content-Length` body reads that many following
  bytes.
- Accepted request lines use `GET`, `POST`, `PUT`, `DELETE` or `HEAD`, a
  target starting with `/`, and the version `HTTP/1.1`.
- Header values have leading and trailing spaces and tabs trimmed. Header
  names match case-insensitively for `Host`, `Content-Length` and
  `Transfer-Encoding`.
- A missing `Host` header is `MissingHost`. A non-numeric or over-long
  `Content-Length` is `InvalidContentLength`. Any `Transfer-Encoding` is
  `ChunkedNotSupported`.
- End of input (EOF) ends the program cleanly with `Result: i32(0)`.

Limits of this version: at most 16 headers, a 512-byte request buffer (bytes
beyond it are dropped), and only ASCII input from stdin. Body presence is not
checked by the parser; the loop reads whatever bytes follow the head.

## Deviations from the design note

The design note sketched `parse_request(raw: borrow string)` and
`header_value(...) -> (borrow string)? from raw`, a `List<HeaderSpan>`, and
`HttpError` as a plain enum. The implementation keeps its original
fixed-size storage under `[build] alloc = false`.

- Headers use `array<HeaderSpan, 16>`. Core Lists also work with fixed
  memory, but this example needs no allocator or reusable pool.
- A `string` cannot be built from runtime bytes without the alloc layer, so the
  parser takes `borrow array<u8, 512>` plus a length. `header_value` returns a
  `ByteSpan` (`start`, `len`) instead of a borrowed string view. The test reads
  the bytes through the buffer.
- `HttpError` must be a derived error with a field, so it wraps the
  `HttpErrorKind` enum in its `kind` field and always has `code` 1.

The `[host] profile = "cli"` host does not need the heap, so the interactive
loop runs in the same `alloc = false` build. No separate alloc-enabled wrapper
is needed.

## Run it

Run from the repository root. Input comes from standard input; end it with
EOF (Ctrl-D in a terminal) or pipe a file:

```sh
cargo run -p memobits-cli -- run --project examples/apps/http11-parser/project.toml < input.txt
cargo run -p memobits-cli -- build --project examples/apps/http11-parser/project.toml
cargo run -p memobits-cli -- run examples/apps/http11-parser/target/memobits/app.wasm --project examples/apps/http11-parser/project.toml < input.txt
```

Because the program is interactive, the standalone Wasm artifact also needs the
project manifest for its CLI host imports (as `text-io` does).

A sample input that parses a GET, a POST with a five-byte body, and one
request with an unknown method:

```text
GET /index.html HTTP/1.1
Host: example.com
Accept:   text/html

POST /api HTTP/1.1
Host: a
Content-Length: 5

hello
BAD / HTTP/1.1
Host: a

```

## Tests

`test fn` items in `src/parser.mb` cover GET and POST parsing, OWS trimming,
the missing `Host` error, a bad `Content-Length`, hex chunk-size parsing, and a
zero-copy header lookup.

```sh
cargo run -p memobits-cli -- test --project examples/apps/http11-parser/project.toml
```

The report ends with this summary line (checked by `crates/memobits-cli/tests/examples_documented.rs`):

```text
test result: ok. 6 passed; 0 failed; 0 filtered out
```

## Expected output

With no input (standard input is closed), the program prints the prompt once,
sees EOF, and returns `0`. Source and standalone Wasm runs print exactly the
following on stdout, with empty stderr (this is checked by
`crates/memobits-cli/tests/examples_documented.rs`).

```text
http-parser> 
Result: i32(0)
```
