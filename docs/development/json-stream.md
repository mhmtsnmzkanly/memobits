# Incremental JSON in portable Core

The [token helpers](../../crates/memobits-core/portable/src/json.mb) scan a
complete borrowed string at a known offset. The
[stream reader and writer](../../crates/memobits-core/portable/src/json_stream.mb)
handle documents split across input buffers, validate the nesting and keep
only a stack and the current token. Neither needs a host capability.

Use a local source dependency as described in the
[portable package](../../crates/memobits-core/portable/README.md).
This example re-encodes three chunks into an 11-byte JSON document.

```text
use portable;
use portable::{JsonEvent, JsonError};

fn relay_temperature() -> u32 ! JsonError {
    var reader := portable::json_reader(4, 64);
    var writer := portable::json_writer(4, 128);
    var out: List<u8> = [];
    let chunks: List<string> = ["{{\"temp", "\":4", "2}}"];
    loop chunk in chunks {
        var cursor := 0u32;
        loop {
            let event := reader.read(chunk, cursor.share())?;
            if event == JsonEvent::NeedInput { break; }
            writer.relay(reader.borrow(), out.share())?;
        }
    }
    if reader.finish()? == JsonEvent::Number {
        writer.relay(reader.borrow(), out.share())?;
    }
    writer.finish()
}
```

## Reading one document

- `json_reader(max_depth, max_token_bytes)` counts open arrays and objects.
  A depth of zero permits only scalar roots. The token limit covers the
  decoded UTF-8 bytes of one key or text value and the exact ASCII spelling
  of one number. It excludes quotes, punctuation and fixed literals.
- Call `read` with a borrowed string or `read_bytes` with a borrowed
  `List<u8>`. The latter can split multibyte UTF-8 sequences. Keep the same
  chunk and its mutable byte cursor until `NeedInput`. Each new chunk
  starts at zero. The reader borrows the chunk only during a call.
- Events are `ObjectStart`, `ObjectEnd`, `ArrayStart`, `ArrayEnd`, `Key`,
  `Text`, `Number`, `True`, `False` and `Null`. A number may leave its
  delimiter at the cursor. The next call processes the delimiter. Empty
  input can signal `NeedInput` at any point.
- Inspect a key, text or number before another read using `len()`,
  `byte_at(index)` and `equals(text)`. For a number, `integer()` returns
  an optional signed 64-bit integer. Fractional and exponent forms and
  integers outside that range retain their original bytes and return
  `None`. To retain a token after advancing, `take_token()` transfers
  the byte List and invalidates that event. This can require a new
  allocation on the next token.
- At EOF call `finish()`. It validates the complete root and returns
  `Done`, or one last `Number` when a root number ends exactly at EOF.
  After that number another finish returns `Done`. Further reads fail.
  An emitted event can precede a later syntax error. Validate completion
  before committing irreversible application changes.

Object members retain their order. The application decides whether to
reject duplicate keys. The grammar rejects comments, a byte-order mark,
trailing commas, extra roots, nonfinite number spellings, malformed UTF-8
and isolated surrogate escapes. Escape decoding preserves Unicode scalar
values without normalization.

## Selecting object members

After a `Key`, call `reader.key_index(names.borrow())` with a caller-owned
`List<string>`. It returns the first matching zero-based index or `None`
for an unknown key or any other event. It compares decoded bytes in order,
without normalization, allocation or retaining the list. The work is linear
in the number of names plus the bytes compared. A repeated key produces a
new event. The caller decides whether to accept it.

Call `reader.skip_value()` on a current key to discard the key and suppress
its following value. It returns `true` once. Outside a current key, including
after `take_token()`, it returns `false` without changing the reader.
Continue calling `read` or `read_bytes` normally. The next visible event
is the next sibling key, the enclosing object end or `NeedInput`. A number
still leaves its delimiter for the parser. Skipping works across chunks
and stores only the parent depth in addition to normal reader state.
It does not skip validation or reduce the token and depth requirements.
Malformed ignored data can still fail the next read or `finish()`.

The [pointer projection](../../benchmarks/development/projection/README.md)
rejects duplicate coordinates, ignores nested history and checks the entire
document before publishing a point.

## Writing to a bounded sink

`json_writer(max_depth, max_buffer_bytes)` appends to a caller-owned
`List<u8>`. For example, `writer.write(JsonEvent::Key, "temp", out.share())`
writes an escaped key in an open object. Follow it with
`writer.write_integer(42, out.share())`. Supply a string for keys and
text, a validated decimal spelling for numbers and `""` for containers,
booleans and null. The writer inserts separators. `relay` uses the current
reader event directly and preserves a number's spelling.

Each write returns its byte count including punctuation. `finish()`
checks that exactly one complete document was written and returns the
cumulative byte count. The caller can send and clear the buffer between
writes. Each complete escaped event and its punctuation must fit the
configured buffer, even if it is empty. An unsuccessful write preserves
the bytes, position and grammar state. The caller can drain the buffer
and retry. Allocator reservations may retain capacity. Externally sent
bytes cannot be rolled back. This API does not build a document tree or
stream fragments of a single token to the sink.

## Errors and limits

`JsonError.offset` is zero-based and counts original input bytes across
chunks, including whitespace. EOF errors use the stream length. A writer
error reports the start of the attempted event in the cumulative output.
Reader parse failures are sticky. Start a new reader after failure.

| Code | Meaning |
| ---: | --- |
| 1 | Invalid syntax, event order or numeric spelling |
| 2 | Empty or incomplete input, or unfinished output |
| 3 | Invalid UTF-8 or unmatched surrogate escape |
| 4 | Open-container depth limit reached |
| 5 | Token or output buffer limit reached |
| 6 | Allocation refused |
| 7 | Cursor outside the chunk, invalid event arguments or operation after finish |
| 8 | Cumulative byte count would exceed `u32::MAX` |

List capacity rounding and allocator metadata also consume memory. The
logical limits do not reserve the entire budget up front. Parsed data
retained by the caller is outside the reader's limits.

Run `mb test --project crates/memobits-core/portable/project.toml json_stream`.
The tests split every input byte into its own chunk, exercise numeric
boundaries, malformed Unicode, size limits and writer retries, and relay
4,096 elements through a two-byte output buffer. The
[one-page pressure fixture](../../crates/memobits-cli/tests/fixtures/portable/json_pressure.mb)
forces reader and writer allocation failure and retries the write after
the pressure subsides.
