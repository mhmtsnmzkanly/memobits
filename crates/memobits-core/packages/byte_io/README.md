# Fixed-buffer byte I/O

Core supplies `ByteView<N>` and `ByteCursor<N>` directly. The
[guide](../../../../examples/guide/src/byte_io_examples.mb) uses them without imports.
Neither type needs console access or allocation.

## Optional source dependency

For an existing project two directories below the repository root that uses
the explicit package, keep the following manifest entry and imports. A type
from this package has a different identity from its embedded counterpart.

```toml
[dependencies.byte_io]
type = "source"
path = "../../crates/memobits-core/packages/byte_io"
import = ["api::ByteView", "api::ByteCursor"]
```

Import the method scope with `use byte_io;` and the types with
`use byte_io::{ByteView, ByteCursor};`. See the
[packet example](../../../../examples/guide/src/byte_io_examples.mb).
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

## Checking the source package

```sh
mb analyze-project --project crates/memobits-core/packages/byte_io/project.toml --lib
```

This checks the source exports. Run the guide tests above for execution and
ownership coverage. `mb check --lib` also checks the binary Wasm ABI, which
cannot represent this package's generic exports (PE006).
