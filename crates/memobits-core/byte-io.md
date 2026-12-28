# Fixed-buffer byte I/O

Core supplies `ByteView<N>` and `ByteCursor<N>` directly. The
[guide](../../examples/guide/src/byte_io_examples.mb) uses them without imports.
Neither type needs console access or allocation.

Run it from the repository root with
`mb test --project examples/guide/project.toml byte_cursor`.

## Checked byte ranges

For an `array<u8, N>`, use `let view: ByteView<5> = ByteView::all();`
when N is 5. For a subrange, bind the optional result first, for example
`let part: ByteView<5>? = ByteView::new(1, 4);`. Match it before use.
Construction succeeds exactly when `start <= end <= N`. An empty range at
N is valid. Bytes can have any value, including invalid UTF-8.

The view holds private offsets and borrows a buffer only during each
operation. The same offsets can select bytes from another array of length N.
Mutation after a read is visible to the next read. Losing an array leaves
no dangling reference in the view. The cursor follows the same rule and
retains its position when switching buffers.

- `view.len()` counts bytes. `view.get(data.borrow(), i)` returns a copy
  in `Some` for a relative index below that length and `None` otherwise.
- `view.is_empty()` tests whether the range contains no bytes.
- `view.slice(start, end)` returns a checked subview using offsets relative
  to the current view. It returns `None` unless `start <= end <= view.len()`.
  Empty subviews at the end are valid. The subview uses the same buffer length
  and does not copy bytes.
- `view.find(data.borrow(), byte)` returns the first matching relative byte
  offset as `u32?`.
  Missing bytes and empty views return `None`. The scan does not allocate.
- `view.visit(data.borrow(), visitor)` lends each byte from start to end
  in increasing address order. The visitor takes `borrow u8`. Returning
  false stops the visit and returns false. Exhaustion returns true, including
  an empty visit. The array stays borrowed for the whole call.
- `var cursor := view.cursor();` creates an independent position at the
  first byte. `cursor.remaining()` counts bytes before the exclusive end.

## Endian operations

Call `cursor.read_u8(data.borrow())` or `cursor.write_u8(data.share(), value)`.
For unsigned 16, 32 and 64 bit values, choose `_le` or `_be`, for example
`read_u32_le` and `write_u64_be`. Little endian puts the least significant
byte first. Big endian puts the most significant byte first. Unaligned
offsets are valid. No operation requires a growable heap.

A successful read returns `Some(value)` and a successful write returns
true. Both advance by the full width. Insufficient remaining bytes give
`None` or false and preserve the cursor and every byte, even when more
storage exists outside the view.

## Embedded bytes

`EmbeddedByteView::all(bytes)` selects an entire immutable embedded resource.
`EmbeddedByteView::new(bytes, start, end)` checks a half-open range and
returns an optional view. `view.slice(start, end)` uses relative offsets.
`view.get(bytes, index)` returns an optional byte. Supply the same resource
when using a view. Operations also check the supplied resource's length.

`view.copy_to(bytes, destination.share(), offset)` copies into a fixed
byte array. It returns false without modifying the array when the complete
range does not fit. `view.matches(bytes, other.borrow(), offset)` compares the
selected bytes with the range beginning at offset in a fixed byte array.
Out-of-bounds ranges return false.

## Fixed buffer transfers

`view.copy_to(source.borrow(), destination.share(), offset)` copies the
selected range from a fixed array into a separate fixed array. The operation
returns false and leaves the destination unchanged if the range does not fit.
`view.matches(source.borrow(), other.borrow(), offset)` compares the range
with bytes starting at the given offset in another fixed array.
An out-of-bounds range returns false.

## Portable variable-length records

The [portable package](portable/README.md) complements the fixed cursors.
See the [Cargo index manifest](../../examples/apps/cargo-index/project.toml)
and [complete reader](../../examples/apps/cargo-index/src/main.mb). Import the dependency with `use portable;` so its
methods are in scope. The [implementation and tests](portable/src/binary.mb)
use an owned List and borrow the source only for each call.

```text
var output := portable::binary_buffer(64);
assert(output.write_utf8("İzmir"));
assert(output.write_var_i64(-16));
let packet := output.finish();
var cursor := portable::binary_cursor();
let name := try cursor.read_utf8(packet.borrow(), 32) else { return 1; };
let delta := try cursor.read_var_i64(packet.borrow()) else { return 2; };
assert(cursor.remaining(packet.borrow()) == 0);
```

A `BinaryBuffer` has a caller-supplied byte limit. `len` and `remaining`
refer to this limit. Capacity rounding, allocator metadata and input data
also need memory. `try_reserve(n)` requests room for n more bytes. Each
write reserves its complete encoding before it changes the output and
returns false on overflow, limit excess or allocation refusal. Earlier
writes remain committed. `clear()` retains capacity for reuse and
`finish()` transfers the entire List.

A `BinaryCursor` starts at zero. Use `position()`, `remaining(data)`
and `seek(data, at)` to inspect and change the offset. A seek beyond
the end fails without moving. Reads accept a fresh `borrow List<u8>`.
Switching inputs preserves the position and every operation rechecks bounds.
A failed read keeps the cursor and destination contents unchanged.

| Buffer write | Cursor read | Encoding |
| --- | --- | --- |
| `write_u8` | `read_u8` | Single byte |
| `write_u16_le`, `write_u32_le`, `write_u64_le` | Corresponding `read_u16_le`, `read_u32_le`, `read_u64_le` | Fixed width, least significant byte first. Replace `_le` with `_be` for big endian. |
| `write_var_u64` | `read_var_u64` | Shortest unsigned base-128 encoding, low group first and continuation in bit seven. At most ten bytes. |
| `write_var_i64` | `read_var_i64` | ZigZag followed by the same unsigned encoding. The first four codes map to 0, −1, 1 and −2. |
| `write_bytes(bytes)` | `read_bytes(data, count, out)` | Raw bytes without a prefix. Reads append to the caller's List. |
| `write_utf8(text)` | `read_utf8(data, limit)` | Unsigned variable-length byte count, then exactly that many UTF-8 bytes. The limit applies to the field, excluding the prefix. |

Reads return a value or `BinaryError`. Its `offset` counts bytes from
the start of the supplied List. `utf8_bytes(data, start, end)` also
decodes an independent half-open range. It uses a 256-byte scratch array
and the existing UTF-8 validator, then appends complete chunks to the result.
A failed append drops the partial output.

| Code | Meaning | Offset |
| --- | --- | --- |
| 1 | Truncation or invalid range | Input length |
| 2 | Unsigned integer overflow | Tenth byte |
| 3 | Redundant high zero group | Last byte |
| 4 | String longer than its limit | Length prefix |
| 5 | Allocation refused | Start of the failed read or UTF-8 chunk |
| 6 | Invalid UTF-8 | Invalid byte or first missing byte |

There is no implicit schema, padding, version negotiation or host I/O.
An application defines record order and handles trailing bytes.
