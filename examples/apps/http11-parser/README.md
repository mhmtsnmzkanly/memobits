# Zero-copy HTTP/1.1 request parser

This CLI example parses ASCII request heads in a 512-byte array.
The method is an enum. Paths and header fields are offsets into that
same array. The host uses `allocator = "fixed"`, so guest memory cannot grow.

[Chunk length parsing](src/parser.mb) folds each byte once, then matches
the decimal and lowercase hexadecimal ranges. Invalid bytes take the
same error path as malformed headers.

- [src/types.mb](src/types.mb): `Method`, `HeaderSpan`, `ByteSpan`,
  `HttpRequest`, the error kinds, and the `HttpError` derived error.
- [src/parser.mb](src/parser.mb): `parse_request`, `header_value`,
  `parse_chunk_size`, and the `test fn` checks.
- [src/main.mb](src/main.mb): the stdin/stdout loop. It reads one request head
  up to a blank line, reads `Content-Length` body bytes, then prints the
  parsed request or the error kind.

## Behavior

- Each request head is read up to its first empty line. A line of spaces or tabs
  is `MalformedHeaders`. Lines may end in LF or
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

## Storage and input limits

Up to 16 headers and the body share a 512-byte request buffer. The loop
ends with `InvalidHead` for oversized or non-ASCII heads. It reports
`InvalidBody` and stops if the declared body does not fit, contains a
non-ASCII scalar or ends early. A partial body is never displayed.
The parser validates the head alone. The CLI checks the body before
printing any spans.

Fixed memory permits allocation in a reusable pool. This example uses
`ByteSpan` offsets and a fixed array of `HeaderSpan` records so that
looking up a header needs no string allocation. Console text uses
`write_str` and the original ASCII spans are printed with `write_scalar`.

## Run it

Run from the repository root. Input comes from standard input; end it with
EOF (Ctrl-D in a terminal) or pipe a file:

```sh
cargo run -p memobits-cli -- run --project examples/apps/http11-parser/project.toml --allow console < input.txt
cargo run -p memobits-cli -- build --core --project examples/apps/http11-parser/project.toml
cargo run -p memobits-cli -- run examples/apps/http11-parser/target/cli/http11-parser.wasm --allow console < input.txt
```

Run the standalone Wasm artifact with `--allow console` to grant console access.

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
cargo run -p memobits-cli -- test --project examples/apps/http11-parser/project.toml --allow console
```

The report ends with this summary line (checked by `crates/memobits-cli/tests/examples_documented.rs`):

```text
test result: ok. 7 passed; 0 failed; 0 filtered out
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
