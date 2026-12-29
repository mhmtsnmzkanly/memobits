# Built-in API and standard operations

See the [quick reference](quick-reference.md),
[known limits](known-limits.md), [feature inventory](feature-inventory.md), and
[runnable guide](../../examples/guide/README.md) for syntax context, open items,
and executable tests.

Conventions used in the tables below:

- **Mode** gives the receiver or argument access mode: `borrow self`, `share self`,
  or owned `self` (moves the receiver). Non-receiver parameters are owned unless
  marked `borrow` or `share`.
- **Layer** indicates whether the operation is available with
  `[host.cli] allocator = "fixed"` (`core`) or requires an allocation-enabled build
  (`alloc`). Core heap operations use the configured guest heap and can exhaust
  a fixed pool.

## Built-in free functions and ownership conversions

### Free operations

User bindings, functions, nominal types, or imports with the same name take precedence over the
built-in free functions (`assert`, `drop`, `replace`, `swap`, `unbox`, and Core `Box`).

| Signature | Layer | Behavior and rules |
| --- | --- | --- |
| `assert(condition: bool) -> Unit` | `core` | Traps (`RE007`: `assertion failed`) with source location when `false`. Works in both ordinary functions and `test fn`. |
| `drop(value)` | `core` | Consumes a whole named owned `string`, `List<T>`, or `Box<T>` local or owned parameter, releasing it immediately. Active loans fail with `BE005`; `var` slots may be reinitialized afterwards. |
| `replace(place, value: T) -> T` | `core` | Evaluates `value` first (may read or move the old value, and may be an `if`/`match` of owners), addresses/bounds-checks `place` (a writable local, `share` parameter, field, array element, or `List` element at any depth, including inside `Box`), swaps bitwise, and returns the old `T` unreleased. |
| `swap(a, b) -> Unit` | `core` | Exchanges writable places of the same type `T` bitwise without copying heap data. Two dynamic indices into the same array or `List` are supported; if they evaluate to the same index, the operation is a no-op. Other overlapping places and conflicts with separate live loans fail with `BE005`. |
| `Box(value: T) -> Box<T>` | `core` | Moves `value` into a single-owner heap box. Works in both allocation modes and can trap when the guest heap is exhausted. `use alloc::Box;` remains accepted for compatibility. Cannot hold references (`borrow`/`share`), `Unit`, or un-admitted `(borrow T)?`. |
| `unbox(b: Box<T>) -> T` | `core` | Consumes an owned `Box<T>` and moves `T` out, releasing the box header. |

An indexed optional slot can be cleared while transferring its previous owner
to the caller. For example, `replace(slots[i], None)` returns the old
`T?` and leaves `None` at that index. This also works for scalar slots.
See the runnable [ownership guide](../../examples/guide/src/ownership.mb).

### Suffix ownership and copy conversions

| Expression | Result | Layer | Behavior and rules |
| --- | --- | --- | --- |
| `expr.borrow()` | `borrow T` | `core` | Creates a read-only loan from a named owner or reference, including primitive fields, tuple slots and elements. A direct internal call can also borrow a supported temporary such as an owned call result or an interpolating literal. Deref-coerces `Box<T>` when `borrow T` is expected. |
| `expr.share()` | `share T` | `core` | Creates an exclusive mutable loan from a `var` owner, a `share` parameter or an aggregate field or element of one. Primitive fields, tuple slots and elements of a named owner can be shared only as immediate `share` arguments (TE017 otherwise). A direct internal call can share a supported temporary owner or projection for that call only. Deref-coerces `Box<T>` when `share T` is expected. |
| `expr.copy()` | `T` | `core` | Explicit value copy for non-`Unit` primitives (`i8`..`i64`, `u8`..`u64`, `f32`, `f64`, `bool`, `char`), reading through references if needed. Aggregates have no automatic copy operation. A record or enum can define its own `copy` method. |

## Text: `string`, `char`, and UTF-8 byte conversions

`string` is an owned contiguous UTF-8 sequence (lowercase `string` only; `String`
fails with `TE001`). Double-quoted string literals support `\n`, `\r`, `\t`, `\\`,
`\"` and interpolation; backtick literals `` `...` `` preserve newlines and
escapes literally without interpolation (escape a backtick as `` `` ``).

### `string` methods

`string` has no `is_empty()`, `contains()`, or `chars()` method — use
`s.len() == 0`, `s.find(needle).is_some()`, and `loop ch in s`.

| Method | Mode | Layer | Behavior and rules |
| --- | --- | --- | --- |
| `len() -> u32` | `borrow self` | `core` | Returns UTF-8 byte length (not scalar count). Works on named places, references, `Box<string>` places, and immediate call/`concat` results. |
| `is_char_boundary(offset: u32) -> bool` | `borrow self` | `core` | Returns `true` if `offset` starts a UTF-8 scalar or equals `len()`; `false` for continuation bytes and `offset > len()`. |
| `byte_at(offset: u32) -> u8?` | `borrow self` | `core` | Reads the raw byte at byte `offset`, or `None` if `offset >= len()`. |
| `scalar_at(offset: u32) -> u32?` | `borrow self` | `core` | Decodes the Unicode scalar at byte `offset` as a `u32` code point, or `None` if out of range or on a continuation byte. |
| `next_scalar(offset: u32) -> (u32, u32)?` | `borrow self` | `core` | Returns `Some((scalar_u32, next_byte_offset))` for a valid scalar start, or `None` if at/past end or on a continuation byte. |
| `starts_with(needle: borrow string) -> bool` | `borrow self` | `core` | Exact UTF-8 prefix check. Empty needle returns `true`. |
| `ends_with(needle: borrow string) -> bool` | `borrow self` | `core` | Exact UTF-8 suffix check. Empty needle returns `true`. |
| `find(needle: borrow string) -> u32?` | `borrow self` | `core` | Byte offset of the first UTF-8 match, or `None`. Empty needle returns `Some(0)`. |
| `split_next(delimiter: borrow string, start: u32) -> (u32, u32, bool)?` | `borrow self` | `core` | Steps from byte offset `start`: returns `Some((field_end, next_start, has_next))`, preserving empty fields. Returns `None` if `start` is not a valid scalar boundary (`start > len()` or continuation byte). Empty delimiter returns `(len(), len(), false)`. |
| `view(start: u32, end: u32) -> (borrow string)?` | `borrow self` | `core` | Lends half-open UTF-8 byte range `[start, end)`. Receiver must be a stable named local or reference (not a temporary). Returns `None` on invalid bounds or non-boundary offsets. Functions may return `(borrow string)? from param`. |
| `slice(start: u32, end: u32) -> string?` | `borrow self` | `core` | Allocates an owned copy of valid half-open UTF-8 byte range `[start, end)`, or returns `None` on invalid bounds or non-boundary offsets. In fixed memory it uses the configured pool and traps if the copy cannot fit. |
| `concat(suffix: borrow string) -> string` | `borrow self` | `core` | Allocates a new owned `string` joining `self` and `suffix`. Use a whole local, a direct slot of a record, tuple, array, List, Box or enum, a supported field assignment, a standalone statement, an immediate read-only method, or an owned or explicitly borrowed direct call argument. Does not forward through `Box`. In fixed memory it uses the configured pool and traps if the copy cannot fit. |
| `push_str(suffix: borrow string) -> Unit` | `share self` | `core` | Appends `suffix` in place with geometric growth. Receiver must be a `var` whole `string` local or direct `share string` parameter (does not forward through `Box`). Fixed-memory growth uses the configured pool and traps if a larger block cannot fit. |
| `try_push_str(suffix: borrow string) -> bool` | `share self` | `core` | Same receiver and alias rules as `push_str`. Returns true after appending, including an empty suffix. Overflow or allocation refusal returns false and preserves the old text. |

### Scalar iteration and string interpolation

- `loop ch in s` (`core`): iterates Unicode scalars as immutable `ch: char` over
  a named `string` local or `borrow string` parameter, holding a read-only
  borrow for the loop body.
- String interpolation `"x = {x}"` (`core`; constant placeholders fold
  statically, while runtime placeholders allocate from the guest heap; `{{` and
  `}}` escape braces): accepts a plain
  in-scope identifier of any integer width, `f32`, `f64`, `bool`, `char`, or
  `string` without moving it (`TE017` for other types). Optional format
  specifiers:
  - Width/alignment (1–1024 UTF-8 bytes): `{x:WIDTH}`, `{x:<WIDTH}`,
    `{x:>WIDTH}`, `{x:^WIDTH}`, `{x:0WIDTH}`.
  - Integer bases: `{n:b}` (binary), `{n:o}` (octal), `{n:x}` / `{n:X}` (hex),
    with optional `#` prefix (`{n:#x}`, `{n:#08X}`).
  - Float precision (0–1024 digits): `{f:.2}`.
  With `[host.cli] allocator = "fixed"`, runtime interpolation uses the configured fixed
  heap pool and traps if the formatted result cannot fit. It emits no
  `memory.grow`.

### UTF-8 operations on `array<u8, N>`

`validate_utf8` and `to_utf8_string` operate on the prefix `0..length`.
The receiver can be a record field or an indexed array. Its borrow starts
before argument evaluation. Handle the owned String result immediately
with `try` or a match that binds the success value, or return it directly.
See the [runnable field and row checks](../../examples/guide/src/text.mb).

Invalid UTF-8, negative `length` or `length > N` produces `Err(Utf8Error)`.
`Utf8Error` derives from `Error` and has public fields `code: u32` and
`offset: i32?`. `view_str` takes a range and reports failure with `None`.

Validation codes 2, 3 and 4 identify an invalid lead byte, a truncated
sequence and an invalid continuation respectively. Offsets identify the
offending byte or the first missing byte.

| Method | Mode | Layer | Behavior and rules |
| --- | --- | --- | --- |
| `validate_utf8(length: i32) -> i32 ! Utf8Error` | `borrow self` | `core` | Validates UTF-8 in `bytes[0..length]` and returns the Unicode scalar count. |
| `view_str(start: u32, end: u32) -> (borrow string)?` | `borrow self` | `core` | Lends the half-open byte range `[start, end)` of an `array<u8, N>` as a `string` without copying or allocating. `None` when `start > end`, `end > N` or the range is not valid UTF-8 (the whole range is validated). An empty range is `Some("")`. The receiver must be rooted in a stable named local or reference, and the array cannot be written while the view is live. A function cannot return such a view yet: `from` sources must be `string` parameters. Works with `[host.cli] allocator = "fixed"`, so it connects `read_into` / `read_line_into` buffers to the `string` methods. |
| `view_str_checked(start: u32, end: u32, validation: share Utf8Error) -> (borrow string)?` | `borrow self` | `core` | Lends the same range as `view_str` and writes status to the supplied record. Success sets code 0 and offset `None`. Invalid bounds set code 1 and offset `None`. Encoding errors use codes 2–4 and offsets relative to the range start. The record can be reused on subsequent calls. No allocation is performed. |
| `to_utf8_string(length: i32) -> string ! Utf8Error` | `borrow self` | `core` | Validates `bytes[0..length]` and copies it into an owned `string`; performs no heap allocation on `Err`. In fixed memory it uses the configured pool and traps if the copy cannot fit. |

## Collections: `List<T>` and `array<T, N>`

### `List<T>` (Core)

Use `List<T>` directly. Existing imports such as `use alloc::List;` and
`use alloc;` with `alloc::List<T>` remain compatible. In fixed memory,
`reserve` and growth can trap if the pool cannot supply a block. Check
`xs.len() < xs.capacity()` before pushing to avoid growth after reserving
space. See [fixed-list](../../examples/topics/fixed-list/README.md).
An empty literal `[]` allocates no
heap block until elements are added. `List<T>` has no `is_empty()` method — use
`xs.len() == 0`.

| Operation / Method | Mode | Layer | Behavior and rules |
| --- | --- | --- | --- |
| `[]` / `[a, b, c]` | — | `core` | Contextual construction when `List<T>` is expected; elements evaluate in written order and owners move in. |
| `List::with_capacity(n)` | — | `core` | Constructs an empty List with capacity for at least `n` elements. The result needs an expected `List<T>` type (usually an annotated binding); allocation failure traps and leaves no partially initialized List. |
| `len() -> u32` | `borrow self` | `core` | Number of elements. Works on locals, references, field/element places, `Box<List<T>>`, and direct, indirect or block-wrapped call results. |
| `capacity() -> u32` | `borrow self` | `core` | Current element capacity. For zero-width elements, capacity follows length. Supports local Lists, places rooted in a local, direct and indirect calls and block results. Reading capacity leaves a named List intact. |
| `reserve(additional: u32) -> Unit` | `share self` | `core` | Ensures capacity for at least `len() + additional` elements; does not change length or shrink existing capacity. |
| `try_reserve(additional: u32) -> bool` | `share self` | `core` | Returns `true` when capacity is available, including when no allocation is needed. Returns `false` if the allocator refuses; on failure the List's length, capacity, and elements are unchanged. |
| `shrink() -> Unit` | `share self` | `core` | Releases unused capacity while retaining elements. An empty List releases its backing allocation and has capacity `0`. |
| `get(index: u32) -> T?` | `borrow self` | `core` | **Primitive elements only** (`TE022` for non-copyable elements; use `xs[i]` in place or `pop()`/`remove()`). Returns `None` when `index >= len()`. |
| `contains(value: T) -> bool` | `borrow self` | `core` | **Primitive elements only** (`TE017` otherwise). Float equality follows IEEE `==`. |
| `index_of(value: T) -> u32?` | `borrow self` | `core` | **Primitive elements only** (`TE017` otherwise). First zero-based match, or `None`. |
| `push(value: T) -> Unit` | `share self` | `core` | Moves `value` onto the end of a mutable `List<T>` place (`var` local, `share` parameter, mutable field/element/`Box`) or an owned temporary List call result. |
| `try_push(value: T) -> T?` | `share self` | `core` | Appends and returns `None` on success. If reservation is refused, returns `Some(value)` with the original value and List contents preserved, including for owner elements. |
| `pop() -> T?` | `share self` | `core` | Removes and returns the last element (`Some(v)` or `None`), retaining capacity. |
| `insert(index: u32, value: T) -> Unit` | `share self` | `core` | Traps `RE007` (`IndexOutOfBounds`) if `index > len()` before growing; shifts `[index .. len)` right and moves `value` in. |
| `remove(index: u32) -> T` | `share self` | `core` | Traps `RE007` (`IndexOutOfBounds`) if `index >= len()`; shifts `[index + 1 .. len)` left and returns `T`. |
| `clear() -> Unit` | `share self` | `core` | Releases all elements and sets length to `0`, retaining allocated storage. For zero-width elements, capacity follows length and becomes `0`. |
| `xs[i]` / `xs[i] = v` | — | `core` | Bounds-checked `u32` indexing (`RE007` if `i >= len()`). Primitives copy on read; non-copyable elements are places (`borrow`/`share`/projections/`match`/`replace`/`swap`; moving out directly is `TE022`; overwriting releases the previous owner). |
| `loop i, x in xs` | `borrow` | `core` | Adds a zero-based `u32` index. The same binding works in List comprehensions. |
| `loop x in xs` | `borrow` | `core` | Binds immutable copies for primitive elements and immutable `borrow T` loans for non-copyable elements. Active loan blocks mutation/moves of `xs` (`BE005`). |

### `array<T, N>` (`core`)

Fixed-length homogeneous array (`N` is a `u32` literal or `u32` `const`; `Bytes`
and `Array<T, N>` are removed). Repeat syntax `[val; N]` evaluates `val` `N`
times in order and is rejected with `TE017` for non-copyable owners.
`array<T, N>` has no `.len()` or `.is_empty()` method — the length `N` is part
of the type.

| Operation / Method | Mode | Layer | Behavior and rules |
| --- | --- | --- | --- |
| `[a, b, c]` / `[]` / `[val; N]` | — | `core` | Array construction. Module-level `const` arrays allow copy scalars and nested const arrays (max `4096` total scalar elements, `8` dimensions, `64` const-expr depth, enforced with `LE006`). |
| `contains(value: T) -> bool` | `borrow self` | `core` | Numeric and `bool` element types only (`TE017` otherwise). |
| `index_of(value: T) -> u32?` | `borrow self` | `core` | Numeric and `bool` element types only (`TE017` otherwise). Returns first zero-based index or `None`. |
| `arr[i]` / `arr[i] = v` | — | `core` | Constant out-of-bounds fails at compile time (`TE008`); dynamic out-of-bounds traps (`RE007`). Non-copyable elements are places with the same rules as `List<T>`. |
| `loop i, x in arr` | `borrow` | `core` | Binds the `u32` position and the element under the same access rules as single-binding iteration. |
| `loop x in arr` | `borrow` | `core` | Binds immutable copies for copyable elements and read-only `borrow T` loans for non-copyable elements (`array<string, N>`). |

Core supplies [ByteView and ByteCursor](../../crates/memobits-core/byte-io.md)
without a package dependency or import.
For a four-byte array, write `let view: ByteView<4> = ByteView::all();`,
then `var cursor := view.cursor();`. A call such as
`cursor.read_u16_be(data.borrow())` returns an optional value.
A failed read or write leaves the position unchanged.
`view.find(data.borrow(), byte)` returns the first matching offset relative
to the view as `u32?`. It scans the selected bytes without allocating.
`view.slice(start, end)` checks relative bounds and returns a subview or
`None`. `view.is_empty()` checks for a zero-length range.

For [static inputs](static-resources.md), `embed_bytes("path")` provides
`EmbeddedBytes.len() -> u32` and `byte_at(offset: u32) -> u8?` without a
separate array. `embed_text("path")` yields a validated string literal.
Both paths start in the declaring package's manifest directory.
Use `EmbeddedByteView::all(bytes)` or `EmbeddedByteView::new(bytes, start, end)`
to select a range. Both fixed and embedded views support checked bulk copies
and comparisons. See [transfer signatures](../../crates/memobits-core/byte-io.md).

The [portable source package](../../crates/memobits-core/portable/README.md)
provides algorithms that specialize at the caller. Add an internal source
dependency as in the [collection report](../../examples/apps/collection-report/project.toml).
Its exported names require the dependency alias.
A `use portable;` declaration activates methods when that alias is
`portable`. See [Core applications](../development/core.md) for bounded
JSON, binary records, policy-based tables, typed context, integer text,
geometry, statistics and UTC.

### Integer-keyed map scoped access

`IntMap<V>.read(key, reader)` calls a borrowed reader with `borrow V` on
a hit. `update(key, writer)` calls a borrowed writer with `share V`.
Both take a u32 key by value and return `R?` for the callback result.
A miss returns `None` without calling the callback. The map stays loaned for the call. A read callback may query the map
through a shared loan. An update holds exclusive access and prevents
reaccess during the callback. An update has no
automatic rollback. Validate changes before writing. The
[guide tests](../../examples/guide/src/core_collections.mb) demonstrate
owned strings and checked integer updates.

## `Box<T>`

`Box<T>` is a Core single-owner heap pointer (1 pointer word). It works in both allocation modes, but construction can exhaust the available guest heap. `use alloc::Box;` remains accepted for compatibility:

- **Construction and extraction**: `Box(value)` moves `value` to the heap;
  `unbox(b)` consumes the box and moves `value` out. Recursive nominal types are
  valid only when recursion passes through `Box` (directly, in `T?`, or in
  `List`).
- **Transparent forwarding**: when a `Box<T>` is in a named local, field, or
  element, field access/assignment (`b.x`, `b.x = v`), indexing (`b[i]`),
  `replace`/`swap`, `match b { ... }` (both in-place and consuming nested
  unboxing), user methods, and built-in `string`/`List` methods (`len`, `get`,
  `contains`, `index_of`, `push`, `pop`, `clear`, `insert`, `remove`, `byte_at`,
  `scalar_at`, `capacity`, `reserve`, `shrink`, etc.) act through the box automatically. Read-only built-in methods also work on temporary `Box` call results,
  except `view`, which requires a stable named owner. `push_str`, `try_push_str` and `concat`
  do not currently forward through a `Box`.
- **Deref coercion**: `b.borrow()` / `b.share()` passed where `borrow T` /
  `share T` is expected lends the boxed `T`.
- **Iterative release**: dropping a recursive `Box` structure runs iteratively in
  O(1) call stack.

## Outcomes (`T?`, `T ! E`, `T ?! E`) and `try`

- **Type forms**: `T?` (optional), `T ! E` (result), and `T ?! E` (identical to
  `T? ! E`). `Option<T>`, `Result<T, E>`, and `Attempt<T, E>` fail with `TE001`.
- **Error bound**: `E` must be `Error` (has `pub code: u32`) or a nominal derived
  error (`type MyErr: Error { ... }`). `Utf8Error` (`pub code: u32, pub offset: i32?`)
  is a compiler-known `Error` subtype. Ancestor `borrow`/`share` coercion works
  for direct internal calls.
- **Prelude constructors**: `Some(v)`, `None`, `Ok(v)`, `Err(e)`.

| Operation | Mode | Layer | Behavior and rules |
| --- | --- | --- | --- |
| `opt.is_some() -> bool` | `borrow self` | `core` | `true` for `Some(_)`. Receiver must be `T?` (`TE007` on `T ! E`). Never moves receiver. |
| `opt.is_none() -> bool` | `borrow self` | `core` | `true` for `None`. Receiver must be `T?`. Never moves receiver. |
| `res.is_ok() -> bool` | `borrow self` | `core` | `true` for `Ok(_)`. Receiver must be `T ! E` or `T ?! E` (`TE007` on `T?`). Never moves receiver. |
| `res.is_err() -> bool` | `borrow self` | `core` | `true` for `Err(_)`. Receiver must be `T ! E` or `T ?! E`. Never moves receiver. |
| `opt ??= value;` | mutable place | `core` | Evaluate the right side and store `Some(value)` only when the target is empty. |
| `opt?.field` or `opt?.method(args)` | — | `core` | Requires an optional receiver (`TE007` otherwise). `None` skips the access and arguments. An optional result passes through, and other results are wrapped in `Some`. |
| `expr?` | — | `core` | Continues with the success value or returns `None` or `Err(e)` early from a function with a compatible result type. |
| `try expr else name { handler }` | — | `core` | Unwraps `T ! E` (`name` binds owned `E` in `handler`) or `T?` (omit `name`; `TE030` if given). On `T ?! E`, unwraps only `!` and yields `T?`. `handler` must yield the success type or diverge (`return`/`break`/`continue`). Never catches traps. |
| `try expr else { handler }` | — | `core` | Same as above without binding the error payload. |
| `target = try expr;` | — | `core` | Installs success value into `target`; leaves `target` unchanged on `Err`/`None` (if RHS does not move it). |
| `try expr;` | — | `core` | Statement form: discards `Err`/`None` (and any unused success value). |

Note: a user-written inherent method named `is_some`/`is_none`/`is_ok`/`is_err`
takes precedence over the built-in predicate; predicates do not auto-deref
through `Box`.

## Numeric types, casts, and integer methods

All integer and float types expose `MIN` and `MAX` as typed constants.
Float bounds are finite. Use `f32::PI`, `f32::TAU` or `f32::EPSILON`
for single precision and `f64::` for double precision.

Runtime float methods follow [IEEE and Wasm rounding](rules.md#4-numbers-and-text).
Use `abs()`, `sqrt()`, `floor()`, `ceil()`, `trunc()` or `nearest()` for a
same-width value. Use `is_finite()` to exclude infinities and NaNs or
`is_nan()` to test for NaN. Rounding to an integer-valued float leaves
conversion to an integer type explicit.

The [portable source package](../../crates/memobits-core/portable/README.md)
provides binary64 `sin`, `cos`, `tan`, `atan2(y, x)`, `hypot`, `exp`, `log`
and `pow`. Pass radians to the trigonometric functions. See the
[edge cases and measured errors](../development/numerics.md#elementary-functions).

### Primitive types and literals

- **Signed integers**: `i8`, `i16`, `i32`, `i64`.
- **Unsigned integers**: `u8`, `u16`, `u32`, `u64`.
- **IEEE 754 floats**: `f32`, `f64`.
- **Other primitives**: `bool`, `char` (one Unicode scalar), `Unit`.
- **Literals**: unconstrained integer literals default to `i32` (`u32` in untyped
  bitwise/shift expressions); unconstrained floats default to `f64`. Supports
  `0x`/`0X`, `0b`, `0o`, `_` digit separators, and explicit suffixes
  (`i8`..`i64`, `u8`..`u64`, `f32`, `f64`, e.g. `1u64`, `0xFF_u8`, `1.5f32`, `0u32..6`).
  Decimal `f` is short for `f32`. Radix literals take integer suffixes only.

### Explicit `as` casts and operator semantics

- **Numeric casts**: `value as Target` is supported for all 100 pairs among
  `i8..i64`, `u8..u64`, `f32`, and `f64` (Rust semantics: integer narrowing keeps
  low bits, widening sign- or zero-extends, float-to-int truncates toward zero
  with `NaN -> 0` and saturation, int-to-float and float narrowing round).
- **Scalar code point**: `c as u32` extracts a `char`'s Unicode scalar value
  (other `char` casts fail with `TE007`).
- **Byte widening helper**: `byte.to_u32() -> u32` on `u8` is equivalent to
  `byte as u32`.
- **Checked integer operators**: `+`, `-`, `*`, `/`, `%`, unary `-`, and
  `+=`, `-=`, `*=`, `/=`, `%=` fail statically (`LE001`/`LE002`) when proven
  invalid and trap (`RE007`) dynamically on overflow, zero divisor, or `MIN / -1`
  (`MIN % -1` evaluates to `0`). Float operators follow IEEE 754 without traps.
- **Bitwise and shift operators**: `&`, `^`, `|`, `<<`, `>>`, compound
  `&=`, `^=`, `|=`, `<<=`, `>>=`, and primitive-only unary complement `~x` work
  on every integer width (`i8..i64`, `u8..u64`). Shift counts are always `u32`;
  a count `>= bit_width` is `LE003` statically and traps (`RE007` `ShiftCount`)
  dynamically. `>>` sign-extends for signed integers and zero-fills for unsigned.

### Integer methods (`i8..i64`, `u8..u64`)

All methods below take `self` by value (`core` layer).

| Method | Signature | Semantics and error/trap behavior |
| --- | --- | --- |
| `bit_and`, `bit_or`, `bit_xor` | `(self, rhs: T) -> T` | Same semantics as `&`, `\|`, `^`. |
| `wrapping_add`, `wrapping_sub`, `wrapping_mul` | `(self, rhs: T) -> T` | Modulo `2^width` arithmetic; never traps. |
| `wrapping_neg` | `(self) -> T` | `0.wrapping_sub(self)`; never traps (`MIN.wrapping_neg() == MIN`). |
| `wrapping_shl`, `wrapping_shr` | `(self, count: u32) -> T` | Masks `count` modulo bit width (`count & (width - 1)`); never traps. |
| `saturating_add`, `saturating_sub`, `saturating_mul` | `(self, rhs: T) -> T` | Clamps to `T::MIN..=T::MAX`; never traps. |
| `checked_add`, `checked_sub`, `checked_mul`, `checked_div`, `checked_rem` | `(self, rhs: T) -> T?` | Returns `None` on overflow, zero divisor, or `MIN / -1` (`MIN.checked_rem(-1)` returns `Some(0)`). |
| `checked_neg` | `(self) -> T?` | Returns `None` on `MIN` for signed types. |
| `checked_shl`, `checked_shr` | `(self, count: u32) -> T?` | Returns `None` when `count >= bit_width`. |
| `overflowing_add`, `overflowing_sub`, `overflowing_mul` | `(self, rhs: T) -> (T, bool)` | Returns `(wrapped_result, overflowed)`. |
| `overflowing_neg` | `(self) -> (T, bool)` | Returns `(wrapped_negation, overflowed)`. |
| `count_ones`, `count_zeros`, `leading_zeros`, `trailing_zeros`, `leading_ones`, `trailing_ones` | `(self) -> u32` | Bit-counting operations at `T`'s width. |
| `rotate_left`, `rotate_right` | `(self, count: u32) -> T` | Bitwise rotation at `T`'s width. |
| `pow` | `(self, exp: u32) -> T` | Checked exponentiation (`0.pow(0) == 1`); `LE001` on static overflow, `RE007` on dynamic overflow. |
| `abs` | `(self) -> T` | Signed integers trap on `MIN.abs()`. Unsigned values have no `abs`. Floating-point values clear the sign bit. |

## Generic construction

Import `core::ops::Construct` for a generic function such as
`fn make<T>() -> T where T: Construct { T() }`. Implement the contract with
`extend Player of Construct { fn construct() -> Self { Player {} } }`
for an empty record. The bound requires an explicit implementation. An
inherent constructor can accept arguments or return a typed error when
called on a concrete type. See [construct_through_a_bound](../../examples/guide/src/generics.mb)
and [explicit_record_constructor](../../examples/guide/src/aggregates.mb).

## `core::ops` operator interfaces

Import from `core::ops` (for example `use core::ops::Add;`) and implement via
`extend MyType of Interface { ... }` to overload operators on nominal types.
Primitive operators keep their fixed built-in semantics; `&&`, `||`, `=`, and
`~` are not overloadable.

| Operator(s) | Interface | Associated types | Required method signature(s) |
| --- | --- | --- | --- |
| `+` | `Add` | `type Rhs; type Output;` | `fn add(self, rhs: Rhs) -> Output;` |
| `-` | `Sub` | `type Rhs; type Output;` | `fn sub(self, rhs: Rhs) -> Output;` |
| `*` | `Mul` | `type Rhs; type Output;` | `fn mul(self, rhs: Rhs) -> Output;` |
| `/` | `Div` | `type Rhs; type Output;` | `fn div(self, rhs: Rhs) -> Output;` |
| `%` | `Rem` | `type Rhs; type Output;` | `fn rem(self, rhs: Rhs) -> Output;` |
| `&` | `BitAnd` | `type Rhs; type Output;` | `fn bitand(self, rhs: Rhs) -> Output;` |
| `\|` | `BitOr` | `type Rhs; type Output;` | `fn bitor(self, rhs: Rhs) -> Output;` |
| `^` | `BitXor` | `type Rhs; type Output;` | `fn bitxor(self, rhs: Rhs) -> Output;` |
| `<<` | `Shl` | `type Rhs; type Output;` | `fn shl(self, rhs: Rhs) -> Output;` |
| `>>` | `Shr` | `type Rhs; type Output;` | `fn shr(self, rhs: Rhs) -> Output;` |
| `-x` | `Neg` | `type Output;` | `fn neg(self) -> Output;` |
| `==`, `!=` | `PartialEq` | `type Rhs;` | `fn eq(borrow self, rhs: Rhs) -> bool;` |
| `<`, `<=`, `>`, `>=` | `PartialOrd` | `type Rhs;` | `fn lt(borrow self, rhs: Rhs) -> bool; fn le(borrow self, rhs: Rhs) -> bool; fn gt(borrow self, rhs: Rhs) -> bool; fn ge(borrow self, rhs: Rhs) -> bool;` |
| `+=` | `AddAssign` | `type Rhs;` | `fn add_assign(share self, rhs: Rhs);` |
| `-=` | `SubAssign` | `type Rhs;` | `fn sub_assign(share self, rhs: Rhs);` |
| `*=` | `MulAssign` | `type Rhs;` | `fn mul_assign(share self, rhs: Rhs);` |
| `/=` | `DivAssign` | `type Rhs;` | `fn div_assign(share self, rhs: Rhs);` |
| `%=` | `RemAssign` | `type Rhs;` | `fn rem_assign(share self, rhs: Rhs);` |
| `&=` | `BitAndAssign` | `type Rhs;` | `fn bitand_assign(share self, rhs: Rhs);` |
| `\|=` | `BitOrAssign` | `type Rhs;` | `fn bitor_assign(share self, rhs: Rhs);` |
| `^=` | `BitXorAssign` | `type Rhs;` | `fn bitxor_assign(share self, rhs: Rhs);` |
| `<<=` | `ShlAssign` | `type Rhs;` | `fn shl_assign(share self, rhs: Rhs);` |
| `>>=` | `ShrAssign` | `type Rhs;` | `fn shr_assign(share self, rhs: Rhs);` |

## Manifest (`project.toml`) and CLI host I/O

### Manifest tables

- `[package]` specifies `name`, optional `version`, optional `src` (default
  `./src`) and optional `default_host` (default `cli`).
- `[host.cli]` or `[host.core]` selects an application `entry` such as
  `"main::main"`. Library packages can provide shared `[exports]`.
  Host-specific exports and dependencies extend shared tables. A duplicate
  name is an error. Select the target with `--host`.
- The selected host table also accepts the following settings.
  - `strip = true` omits source trap locations.
  - `stack_size`: bytes, default `1048576` (1 MiB), valid range `4096..=268435456`,
    must be a multiple of `16` (`PE007` otherwise).
  - `allocator` defaults to `"growable"`. With `"fixed"`, initial and maximum Wasm memory
    sizes match and generated code contains no `memory.grow`. Lists, boxes
    and owned strings can reuse space in the fixed pool.
  - `fixed_heap_pages` applies only with `allocator = "fixed"`. An explicit limit
    is never raised. It must be 1–65,534 pages, with a total limit of
    65,535 pages including the stack and static data. Each page is 64 KiB.
    Modules without allocator helpers reserve no pool.
  - When the limit is omitted, the compiler estimates reachable constant
    List capacities, Box payloads and known String byte lengths. It includes
    headers, alignment and allocation size classes, with a one-page minimum
    when a pool is needed. It counts a construction site once, even inside a
    loop, and may count both sides of a branch. This estimate cannot guarantee
    that dynamic allocations will fit.
  - The CLI host accepts `permissions.required = ["console"]` or
    `permissions.optional = ["console"]`. The core host has no console.

Source dependencies inherit the root memory policy. Conflicting explicit
settings are rejected. A fixed build rejects binary dependencies with a
growable memory declaration or a `memory.grow` instruction, including
embedded packages. A separately instantiated module has its own memory.
The page count is per module, not a process-wide host limit.

### Scoped HTTP

Request `http` under `[host.cli]` and use `use host::cli::http;`. The
[embedding SDK](../../crates/memobits-runner/README.md#http-adapters)
binds nonzero destination IDs to exact HTTPS URLs. No standalone runner
supplies a transport, including with `--allow all`. Optional calls add
`! Permission`. The grant query is `http::Permission::http()`.

| Required operation | Result |
| --- | --- |
| `http::start(destination)` | A new `u32` handle, or 0 for an unlisted destination or exhausted slots |
| `http::poll(id)` | A `u32` status. One poll processes at most one transport event. |
| `http::body(id)` | Owned `string?` after completion, including empty text and HTTP error bodies. Requires growable allocation. |
| `http::close(id)` | 1 for a released handle, 0 when already closed or unknown |

Poll returns 0 while pending. Codes 1 through 6 mean invalid handle,
transport failure, timeout, size limit, invalid UTF-8 and rejected
redirect respectively. Completed responses return their HTTP status
(200–299 or 400–599). Terminal results are stable until close.
Read the body before closing. Avoid tight polling loops. A poll can
return pending repeatedly and each call consumes guest fuel.

Each execution allows four simultaneous handles and 32 starts in total.
A request has a ten-second deadline and up to 4096 polls. Headers are
limited to 16 KiB and the decoded body to 256 KiB per request. No
redirect is followed. See the [scripted tests](../../crates/memobits-cli/tests/http_host.rs).

### Custom host functions

Declare each operation with its exact scalar signature. Use up to 16
`i32`, `i64`, `f32` or `f64` parameters and one of those results or `unit`.
Use an ASCII identifier up to 128 bytes. The names `_`, `Permission`,
`granted` and `console_granted` are reserved.

```toml
[host.cli]
entry = "main::main"
permissions.optional = ["custom"]

[host.cli.custom]
record = { params = ["i32"], result = "unit" }
```

Import `use host::cli::custom;` and call `custom::record(42)`. Optional
calls return a permission error when no registry was supplied. Check
`custom::Permission::custom()` for the service grant. See the
[reporter](../../examples/topics/optional-console/README.md) and the
[Rust SDK](../../crates/memobits-runner/README.md).

Use `mb platform` or `mb-runtime platform` with an explicit policy for
[hosted event programs](../../crates/memobits-runner/platform/README.md).
They use the custom scalar registry and preserve the Core instance across
turns. Shared services include timer, HTTP, streaming and key/value operations.
The [native SDK](../../crates/memobits-runner/platform/sdk/native.mb) also
exposes named directory grants, fixed commands and bound SQLite statements.
None of these operations changes `host::cli::http` or ordinary `run` grants.

The [Web platform builder](../../crates/memobits-runner/web/platform/README.md) supplies the wire imports and SDK modules for browser projects. Browser [streaming](../../crates/memobits-runner/web/platform/services.md), [GPU](../../crates/memobits-runner/web/platform/gpu.md) and [capture](../../crates/memobits-runner/web/platform/graphics.md) depend on explicit grants. They are outside the Core prelude.

The [browser example](../compiler/browser-applications.md) uses required custom imports to submit UI commands and asynchronous requests. Its adapter dispatches completion events through the existing entry on the same instance.

### Clocks and randomness

Request the services you use under `[host.cli]`. For example, set
`permissions.required = ["wall", "monotonic", "random"]`, then import
`use host::cli::{time, random};`. Each operation takes no arguments.

| Required call | Type | Interpretation |
| --- | --- | --- |
| `time::unix_ms()` | `i64` | Milliseconds since the Unix epoch, rounded down. Clock corrections can move time backwards. [Clock precision](https://doc.rust-lang.org/std/time/struct.SystemTime.html) depends on the operating system. |
| `time::elapsed_ns()` | `i64` | Nanoseconds from the native launch snapshot. Two samples can be equal. |
| `random::next_u32()` | `u32` | One OS random sample. Repetition is possible. |

Optional calls add `! Permission`. Denial returns code 1 without sampling.
An unavailable native source or an out-of-range clock traps. The
[guide](../../examples/guide/src/host_services.mb) checks access without
assuming a particular time or random value. For reproducible engine tests
use [scripted samples](../../crates/memobits-host/README.md#scripted-samples).

### CLI service modules

Import `use host::cli::{io, fs, time, args, env, http, random, custom};`
only for requested services. Each module exposes the operations selected
by the manifest. `io::write` and `io::print` borrow a string and write UTF-8.
`io::writeln` and `io::println` add LF. `io::flush(1)` flushes stdout and
`io::flush(2)` flushes stderr. The compiler infers N for `io::read_into`,
`io::read_line_into` and `io::write_bytes` from the fixed byte array.
`time::unix_ms` and `time::elapsed_ns` keep independent clock grants.

### Named files

Request `permissions.required = ["fs_read", "fs_write"]` under `[host.cli]`
and import `use host::cli::fs;`. Request only the services
you need. For example, bind `source` to an input and `report` to a new
output with `--allow-read source=input.txt --allow-write report=output.txt`.

| Call with required access | Result |
| --- | --- |
| `fs::read("source")` | Owned `string?`. Missing names yield None. Empty files yield Some(""). Requires growable allocation. |
| `fs::create("report", "hello")` | `u32` equal to 1 on success or 0 for an unlisted name, a spent grant, exhausted quota or failed creation or write. Both arguments are borrowed. |

`fs::delete(name)`, `fs::move(source, destination)` and
`fs::rename(source, destination)` borrow logical names and return `u32`.
See [file grants](../../crates/memobits-cli/README.md#file-grants) for
the separate destructive permissions and one-shot limits.

Optional requests add `! Permission`. Check the service with
`fs::ReadPermission::fs_read()` or `fs::WritePermission::fs_write()`.
An individual name can still be absent. See the
[guide](../../examples/guide/src/host_services.mb) and
[runner limits](../../crates/memobits-cli/README.md#file-grants).

### Process inputs

Under `[host.cli]` set `permissions.required = ["args", "env"]` and import
`use host::cli::{args, env};`. Use `permissions.optional` for recoverable denial.
The [guide](../../examples/guide/src/host_services.mb) shows both outcomes.

Grant exact environment keys with `--allow-env NAME`. Use `--allow-cwd WORKDIR`
to expose the UTF-8 launch directory under `env::get("WORKDIR")`. A snapshot
is limited to 32,768 bytes for that alias. The guest has no path-based access.

| Required call | Result | Meaning |
| --- | --- | --- |
| `args::count()` | `u32` | Number of tokens after `--`, excluding the executable |
| `args::get(0)` | `string?` | First token, or None when out of range |
| `env::get("MODE")` | `string?` | Value of the borrowed key, or None for an absent or unlisted name |

Both getters return owned UTF-8 text and require growable allocation.
An empty value is present. Optional calls add a permission error result
(code 1). Check `args::Permission::args()` or `env::Permission::env()`
to inspect the startup grant. Input services support native Core and Component artifacts. See [runner flags](../../crates/memobits-cli/README.md#process-inputs).

### Supported CLI console capabilities (`memobits:console`)

Request `console` in `project.toml`. Import `use host::cli::io;` in any module.
Call `io::write_i32(42);` or pass a buffer whose length determines N.
Optional calls return a permission outcome. See the [runnable example](../../examples/topics/optional-console/src/main.mb).
The native CLI provider supports Core and Component streams.
See the [Component import limits](component-model-contract.md).

| Import name | Required signature | Behavior |
| --- | --- | --- |
| `write_i32` | `write_i32(value: i32);` | Prints `Host i32: <value>` to stdout. |
| `read_scalar` | `read_scalar() -> u32;` | Reads one UTF-8 Unicode scalar from stdin; returns `0x110000` at EOF. Errors on invalid or truncated UTF-8. |
| `write_scalar` | `write_scalar(value: u32);` | Writes one Unicode scalar to stdout without a trailing newline. Errors on invalid scalar values. |
| `write_str` | `write_owned(value: string);` or `write_str(text: borrow string);` | Writes a UTF-8 string to stdout without a trailing newline and without guest allocation (works with `[host.cli] allocator = "fixed"`, static literals, heap strings, and borrowed views). Traps on out-of-bounds memory or invalid UTF-8. |
| `read_line` | `read_line() -> string?;` | Reads one line from stdin and returns it as an owned `string` without its `\n` or `\r\n` ending, or `None` at EOF. An empty line is `Some("")`; a last line without an ending is still returned. Needs the alloc layer (`[host.cli] allocator = "fixed"` is rejected) because the guest reserves the storage. Errors on invalid UTF-8. Shares stdin's buffer with `read_scalar`, so the two can be mixed. |
| `write_error` | `write_error(text: borrow string);` | Writes UTF-8 to stderr and flushes. |
| `write_byte` | `write_byte(value: u32);` | Writes one raw byte to stdout. Values above 255 trap. |
| `write_bytes` | `write_bytes(data: borrow array<u8, N>) -> u32;` | Writes the whole buffer to stdout and returns N. No UTF-8 conversion or guest allocation. |
| `flush` | `flush(stream: u32);` | Flush stdout (1) or stderr (2). Flush raw output before waiting for input. |
| `is_terminal` | `is_terminal(stream: u32) -> u32;` | Returns 1 for a terminal and 0 otherwise. Accepts stdin (0), stdout (1) and stderr (2). |
| `read_into` | `read_into(buffer: share array<u8, N>) -> u32;` | Fills the start of the buffer with raw stdin bytes using one read and returns the count; `0` means EOF. No allocation (works with `[host.cli] allocator = "fixed"`) and no UTF-8 validation. `N` is the declared array length. |
| `read_line_into` | `read_line_into(buffer: share array<u8, N>) -> i32;` | Writes one stdin line without its `\n` or `\r\n` into the buffer and returns its byte count; `-1` means EOF. A line longer than `N` is an error (the line is consumed), never silently truncated. No guest allocation or UTF-8 validation. The host buffers at most N bytes plus the line ending and drains excess input. Bytes after the count stay unchanged. |

Example `project.toml` snippet:

```toml
[package]
name = "console-app"

[host.cli]
entry = "main::main"
allocator = "growable"
stack_size = 1048576
permissions.required = ["console"]
```

`read_line` uses a two-step core Wasm contract so the host never allocates in
guest memory: `memobits:console.read_line_len() -> i32` reads and keeps one line
and returns its UTF-8 byte length (-1 at EOF), then
`memobits:console.read_line_copy(ptr: i32, len: i32)` writes the pending line
into storage the guest reserved from its own allocator. A compiler-generated
wrapper hides both calls behind `read_line() -> string?`.

The two buffer imports declare a
`share array<u8, N>` parameter in source; the generated wrapper passes the array
address and `N` to the host as `(ptr, len)`.

With the console permission requested above, bind `read_line` in source.

```memobits
use host::cli::io::read_line;

fn main() -> u32 {
    match read_line() {
        Some(line) => line.len(),
        None => 0,
    }
}
```

Example `io::write_owned` usage (also works with `[host.cli] allocator = "fixed"` for static strings and `.view(...)` slices):

```memobits
use host::cli::io::write_owned as write_str;

fn main() -> i32 {
    write_str("Hello, Memobits!\n");
    0
}
```

When running or testing a prebuilt `.wasm` artifact that uses host imports, pass
`--allow console` to `mb run` or `mb test`. See the
[CLI reference](../../crates/memobits-cli/README.md) and
[host capability example](../../examples/topics/host-capability/README.md).
The [component host table](component-model-contract.md#host-imports-v1) lists
which operations can cross the WIT boundary.

## Diagnostic code prefixes

Diagnostics render as `error[XXnnn]: message` (or `warning[MWnnn]: message`).

| Prefix | Category | Common codes and meaning |
| --- | --- | --- |
| `SE` | Syntax | Lexer and parser errors (`SE001` lexical/literal/interpolation syntax, `SE002` misplaced or unsupported syntax). |
| `NE` | Name | Name resolution errors (`NE003` unknown name / missing `alloc` import, `NE004` unknown local variant, `NE006` duplicate variant). |
| `TE` | Type | Type checking, arity (`TE010`), mutability (`TE004`), cast/operator (`TE007`), out-of-range literal/index (`TE008`), pattern errors (`TE030`–`TE032`), partial-move/extract (`TE022`), `allocator = "fixed"` heap operation (`TE033`), removed spelling (`TE001`). |
| `BE` | Borrow | Ownership and loan errors (`BE001` use after move/drop, `BE005` overlapping live loan or non-disjoint `swap`). |
| `ME` | Module | Module import, visibility (`ME007`) or missing export (`ME006`). Legacy Box imports resolve in either allocation mode. |
| `LE` | StaticOperation | Compile-time evaluation and backend limits (`LE001` overflow, `LE002` division/rem by zero, `LE003` shift count, `LE004` const cycle, `LE005` non-const initializer, `LE006` const array/depth/work limit, `LE900` backend layout/frame/gate limit). |
| `PE` | Project | Manifest, CLI, and formatter errors (`PE001` I/O, `PE002` TOML, `PE003` validation, `PE004` CLI usage, `PE006` target/export, `PE007` `[host.<name>]` setting, `PE008` `mb fmt` self-check). |
| `RE` | Runtime | Wasm runtime failures (`RE001` invalid Wasm, `RE002` unsupported host import, `RE003` instantiation, `RE004` missing export, `RE005` signature, `RE006` fuel exhausted, `RE007` guest trap such as overflow/bounds/`assert`, `RE008` stack overflow, `RE009` invalid outcome entry adapter). |
| `MW` | Migration | Reserved non-failing warning channel (no warnings currently emitted; removed spellings fail with `TE001`). |

### Unicode source package

[Unicode 17](../../crates/memobits-core/unicode/README.md) supplies
`next_grapheme`, `grapheme_count`, `nfc`, `nfd`, `nfkc`, `nfkd`,
`try_nfc`, `try_nfd`, `try_nfkc`, `try_nfkd`,
`try_lowercase`, `try_uppercase`, `try_case_fold` and `try_turkic_fold`
as an opt-in dependency. The [client](../../benchmarks/unicode-client/src/main.mb)
uses byte offsets and explicit normalization. Built-in comparisons are unchanged.
