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
