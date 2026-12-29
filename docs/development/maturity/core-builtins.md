# Built-in collection and byte contracts

The [generated inventory](core-api.md) covers registered scalar operations and
source packages. These additional compiler operations are selected by the
[type checker](../../../crates/memobits-analysis/src/types.rs) and its
[List implementation](../../../crates/memobits-analysis/src/types/lists.rs).
The [language reference](../../language/builtins-and-stdlib.md) gives receiver
restrictions and diagnostics. All operations use guest memory and need no host.

## List<T>

| Operation | Cost and outcome |
| --- | --- |
| `List::with_capacity(n: u32) -> List<T>` | Allocates capacity, may trap on refusal. |
| `len(borrow self) -> u32`, `capacity(borrow self) -> u32` | O(1), no allocation. For zero-width elements capacity follows length. |
| `get(borrow self, index: u32) -> T?` | O(1), copies primitive elements only, None outside bounds. |
| `contains(borrow self, value: T) -> bool`, `index_of(borrow self, value: T) -> u32?` | O(n), primitive elements only. First match for index_of. |
| `push(share self, value: T)`, `try_push(share self, value: T) -> T?` | Append in amortized O(1), O(n) on growth. push may trap. try_push returns the original owner on refusal and None on success. |
| `reserve(share self, additional: u32)`, `try_reserve(share self, additional: u32) -> bool` | O(n) on growth. reserve may trap. try_reserve leaves the List unchanged on refusal. |
| `pop(share self) -> T?` | O(1) plus ownership transfer, None when empty. |
| `insert(share self, index: u32, value: T)`, `remove(share self, index: u32) -> T` | O(n) shifts. Invalid indices trap. Insert may also trap on growth. |
| `clear(share self)`, `shrink(share self)` | clear drops elements and retains allocated storage. Zero-width capacity follows length. shrink may move storage and releases unused capacity. |
| `xs[i]` | O(1), checked indexing. Primitive reads copy; other values are places. Out-of-bounds access traps. |

[Guide tests](../../../examples/guide/src/collections.mb) and
[receiver tests](../../../crates/memobits-cli/tests/core_receiver_matrix.rs)
provide family evidence. The [allocator pressure tests](../../../crates/memobits-cli/tests/portable_v3.rs)
exercise refusal through portable operations.

## Outcomes and references

`T?.is_some()`, `T?.is_none()`, `(T ! E).is_ok()` and
`(T ! E).is_err()` inspect a borrowed outcome in O(1). The
[guide](../../../examples/guide/src/enums_outcomes.mb) provides examples.
Borrow and share create loans subject to ownership checking. Copy requires a
copyable value. Scalar conversion with `to_u32` follows the supported
conversion rules. See the [ownership guide](../../../examples/guide/src/ownership.mb).

## Byte arrays

`validate_utf8` and `to_utf8_string` validate a fixed byte array with a
logical length, returning a Result with Utf8Error. Validation scans O(n);
conversion allocates owned text and can trap on allocation refusal.
`view_str(start, end)` and `view_str_checked(start, end, error)` lend
validated UTF-8 from a stable array place. The latter receives a shared error
destination. Bounds and UTF-8 errors are reported without copying the bytes.
See the [byte guide](../../../examples/guide/src/byte_io_examples.mb).

## String append, array search and static inputs

`push_str` and `try_push_str` require a whole mutable string local or direct
`share string` parameter. Both append a borrowed suffix. The former can trap
on allocation refusal, while the latter returns false and preserves the text.
See the [append checks](../../../examples/guide/src/text.mb) and
[string contract](../../language/builtins-and-stdlib.md).

Fixed arrays support `contains(value)` and `index_of(value)` for numeric and
Boolean elements. Both scan the array and the latter returns the first index
or None. See the [array contract](../../language/builtins-and-stdlib.md#arrayt-n-core).

`embed_bytes(path)` provides an EmbeddedBytes handle with length and checked
byte access. `embed_text(path)` produces a validated string literal. Paths
are relative to the declaring package manifest. See [static inputs](../../language/static-resources.md).
