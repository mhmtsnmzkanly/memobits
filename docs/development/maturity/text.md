# Text and byte memory policy

The [Unicode package](../../../crates/memobits-core/unicode/README.md) offers
fallible normalization and casing. Inputs are borrowed and results are owned.
Normalization orders scalar runs and encodes through a four-byte stack buffer.
Long unordered runs use linear scratch storage and a 256-entry stack count
array. Capacity refusal returns None and releases partial storage. The original
normalization functions trap on refusal. Tables are embedded without host calls.

| Operation | Allocation and failure |
| --- | --- |
| `portable::join`, `surround` | Owned output, infallible growth. Use `try_join` for a byte limit and refusal as None. |
| `portable::quoted_string`, `quote` | Whole owned strings, infallible growth; malformed quoted input returns None. |
| `portable::json_reader` | Incremental events, bounded nesting and token size. Errors carry byte offsets. Token limit is code 5, allocation refusal code 6. Reader errors are sticky. Discard the reader to recover. |
| `portable::json_writer` | Writes to a caller-owned byte list with a byte limit. Reserves before emitting; failed writes preserve visible bytes and grammar state. |
| `portable::binary_buffer` | Bounded byte list, writes report false on refusal or limit. |
| `portable::utf8_bytes` | Validates and copies bounded chunks; reports invalid UTF-8 or allocation refusal as an error. |
| `array<u8, N>.to_utf8_string(length: i32) -> string ! Utf8Error` | Validates the prefix before copying. Allocation refusal traps. |

The [collection report](../../../examples/apps/collection-report/src/main.mb)
uses whole-string JSON helpers for small fields. A 100,002-byte quoted field
with a one-page fixed heap reproduced RE007 in `quoted_string` at
`input.slice`. Using the same embedded field with `json_reader(8, 1024)`
reported code 5 under the same heap limit. The [stream report](../../../examples/apps/stream-report/src/main.mb)
shows bounded input buffer reuse and event draining. The reader still needs
space for its current decoded token and nesting stack.

The [Unicode low-memory test](../../../crates/memobits-core/unicode/verify_low_memory.py)
checks refusal for all four normalization forms and casing, then successful
recovery on a small input. Run it with a built mb executable. The
[conformance runner](../../../crates/memobits-core/unicode/verify.py) checks
both normalization API families against pinned Unicode 17 data.
