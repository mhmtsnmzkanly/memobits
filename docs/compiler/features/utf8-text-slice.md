# UTF-8 text and the first executable slice

> **Staged design record.** The first-slice and later-operation sections were
> written across multiple implementation stages; their “later” and “gated”
> statements may be historical. Current language support is summarized in the
> [roadmap](../../roadmap.md), with binding rules in [accepted decisions](../../language/decisions.md).

[Accepted Memobits decisions](../../language/decisions.md) give string literals owned
`String` semantics, require UTF-8, and separate byte length from scalar
iteration. This record combines shipped API details with proposals for future
text views and iteration; the [roadmap](../../roadmap.md) is the current status
summary.

## Ownership and validity

Rust `String` owns growable UTF-8 text. Rust `str` is the text slice type,
usually accessed as `&str`. Rust string literals have type `&'static str`.
[Rust String](https://doc.rust-lang.org/std/string/struct.String.html) ·
[Rust str](https://doc.rust-lang.org/std/primitive.str.html) ·
[Rust literal expressions](https://doc.rust-lang.org/reference/expressions/literal-expr.html#string-literal-expressions)

In Memobits, `String` follows existing aggregate move rules. An internal
`borrow string` parameter provides read-only access to the whole owner
under the existing loan rules. Local substring views use
`(borrow string)?` and carry a loan of their source. Returning a view ties the
result to a named parameter with `from name`; direct calls, function-value
calls, and `if`/`match` result joins are implemented. `share string` is exclusive access under
the existing ownership rules. Future text mutations through it must preserve
UTF-8, and require an API of their own.

Every safe string and text view contains valid UTF-8 for Unicode scalar
values. Literal construction establishes the invariant. Later construction
from arbitrary bytes must validate before yielding text. Raw bytes can stay
in byte buffers. The [guest validator](../../../examples/apps/utf8-validator/README.md)
already exercises that distinction.

## Executable literals and ownership

Double-quoted literals carry UTF-8 text and support `\n`, `\r`, `\t`, `\\`,
and `\"`. Physical LF and CR are rejected inside double quotes. A literal
with `{name}` placeholders is an interpolation (see
[the G4 decisions](../implementation-details.md#shipped-g4-details-2026-11-24)). `{{` and
`}}` are literal braces, and a literal without placeholders is static text.

Backtick-delimited raw literals preserve UTF-8 text, physical line endings,
indentation, braces, double quotes, and backslashes. Two consecutive backticks
inside the literal produce a single backtick. The first line break after the
opening delimiter and whitespace before the closing delimiter are part of the
value. A raw literal has no interpolation or backslash escapes. Both forms
require a closing delimiter. The [runnable text guide](../../../examples/guide/src/text.mb)
demonstrates both forms.

String literals retain their UTF-8 payload in typed IR. Ownership checks and
execution use the same IR. Owned bindings and internal calls transfer the
whole value, including owned returns. Internal `borrow string` parameters
use the existing last-use loan rules. A whole assignment through a
`share string` replaces the descriptor under the usual exclusive access rules.

Wasm places reachable literal bytes after the guest stack and any outcome
entry return cell. Frame cells carry a private 32-bit address and byte
length at offsets 0 and 4, and a heap block header address at offset 8.
Static literal descriptors use zero for the header address.
Literal encoding, descriptor loads and frame
layout share one private Wasm layout definition. Moving a String copies the
descriptor through aggregate call and storage paths. Guest code has no
operation that writes to the literal bytes. For an
outcome entry, the runner's existing memory export still exposes linear
memory to the embedding host. Internal `string ! E` can store a
static String in its `Ok` payload. A heap-backed `Ok` is supported when a
local Result binding is immediately followed by a same-function consuming
match with explicit `Ok(value)` and `Err` arms. A direct internal call can
return a heap-backed Result to the same consuming match shape, with or
without a single intervening binding. Other embedded String storage,
borrowed String payload matches, and exported String signatures remain
gated.

## Byte length

Call `.len()` on a String expression, an owned binding, or a whole-string
reference to read its descriptor's UTF-8 byte length as `u32`. The read
obeys move and loan rules and leaves the receiver available after the call.
Byte semantics follow Rust.
Heap allocation, capacity, growth, cleanup, and external text ABI remain
later work. [Rust str::len](https://doc.rust-lang.org/std/primitive.str.html#method.len)

Call `.is_char_boundary(offset)` with a `u32` byte offset on the same
receivers. It returns `bool`. Zero and the byte length are boundaries,
including zero for empty text. Within the string, any byte that starts a
scalar is a boundary. Continuation bytes and offsets above the length return
false. The read-only receiver loan stays live while evaluating the offset.
Wasm checks the unsigned offset before reading a byte.
[Rust str::is_char_boundary](https://doc.rust-lang.org/std/primitive.str.html#method.is_char_boundary)

`.byte_at(index: u32)` returns an owned `u8?`. It reads raw UTF-8
bytes, including continuation bytes. An unsigned bounds check returns
`None` at or beyond the byte length before any byte load. The receiver
follows the same loan rules as the boundary check.

`.scalar_at(index: u32)` returns an owned `u32?`. The index is a
UTF-8 byte offset. `Some` contains the scalar's numeric Unicode value, for
example 233 for `é`. The existing `u32` type covers the full scalar range
without introducing a public character type. A continuation byte or an
offset at or beyond the byte length returns `None`. Strings already contain
valid immutable UTF-8. After checking the index, Wasm checks the remaining
length against the lead byte's width before loading any trailing bytes.

The language guide demonstrates scalar traversal with a loop: it reads
`.scalar_at(offset)`, advances by the decoded scalar's UTF-8 width, and counts
visited scalars. This keeps scalar count distinct from `.len()` while
preserving byte-offset access. Empty, ASCII, multibyte and supplementary
examples check both quantities. This is source-level traversal; a general
String iterator API remains unimplemented.

The [runnable guide](../../../examples/guide/src/text.mb)
checks empty, ASCII, and multibyte text from source and standalone Wasm.
CLI tests cover owner reads during a read-only loan, last-use release,
and rejected reads after a move or during a live exclusive loan.

## Advancing by one scalar

`text.next_scalar(offset)` takes a `u32` byte offset and returns `(u32, u32)?`.
The tuple contains the Unicode scalar value and the byte offset immediately
after it. End of input, offsets beyond the end, and continuation-byte offsets
return `None`. A successful step over the last scalar returns the byte length
as its next offset. The operation borrows the receiver and does not allocate.

Use Rust's operations as semantic references for future iteration APIs.
`.byte_at` reads encoded bytes and `.scalar_at` reads one Unicode scalar at a
byte offset; a source loop can report scalar starting offsets. An individual
scalar may be only part of a user-perceived character. A dedicated iterator
representation and scalar sequence API remain open; the shipped method names
and the `u32` scalar result are established.
[Rust str::bytes](https://doc.rust-lang.org/std/primitive.str.html#method.bytes) ·
[Rust str::char_indices](https://doc.rust-lang.org/std/primitive.str.html#method.char_indices)

The runnable guide already walks mixed text with an explicit loop. It reads
each scalar with `scalar_at`, advances by that scalar's UTF-8 width, and
checks the starting byte offsets and final length.

## Prefix, suffix, and substring search

`text.starts_with(needle)` and `text.ends_with(needle)` return `bool`.
They check whether the bytes of `needle` occur at the start or end of
`text`. `text.find(needle)` returns `u32?`, with the earliest matching byte
offset or `None`. An empty needle is both a prefix and a suffix of every
string and is found at offset zero, including in an empty string.

These operations compare exact UTF-8 bytes and borrow their inputs. They
allocate no heap storage and work with `[build] alloc = false`. For example,
`"😀éx".find("é")` returns `Some(4)`. Byte positions can be passed to
`slice` where an owned substring is needed.

## Delimiter-based splitting

`text.split_next(delimiter, start)` returns `(u32, u32, bool)?`.
Start with byte offset `0`. A result of `Some((end, next, true))` gives
field range `[start, end)` and the byte offset `next` immediately after
the delimiter. Pass `next` to the next call. A result of
`Some((len, len, false))` gives the final field and ends iteration.
`None` means that `start` is outside the string or inside a UTF-8 scalar.

Leading, consecutive, and trailing delimiters produce empty fields.
For example, splitting `",x,"` at commas gives the ranges `[0, 0)`,
`[1, 2)`, and `[3, 3)`. The empty string has one empty field. An empty
delimiter yields the remainder as a single field. Comparisons use exact
UTF-8 bytes and each step takes the first matching delimiter at or after
`start`. Overlapping separators are skipped by resuming after the whole
matched delimiter.

The method borrows both strings and needs no heap allocation. Use `view`
to read a returned range as borrowed text or `slice` to keep an owned copy.

## Building text incrementally

Start with a mutable `string` and use `push_str(piece)` to append UTF-8
text. The receiver is a mutable whole String local or a direct
`share string` parameter. Appending through a read-only loan is rejected.
The receiver and argument still follow the existing loan rules.

A heap-owned string can append into spare capacity. When it needs more
space, the allocator can reserve a larger block, copy the old text once,
and move the string to the new block. This lets repeated small appends
reuse capacity for several steps. Literal-backed strings move to heap
storage when they first need to grow. Normal owner cleanup releases the
final allocation, and allocation failure follows the existing guest heap
trap behavior.

The [CSV example](../../../examples/apps/csv/README.md) borrows each source
piece with `view` and appends it to an owned output string while decoding
doubled quotes. The view avoids intermediate substring copies.

## Owned substring

`text.slice(start, end)` takes two `u32` offsets and returns `string?`. It
borrows the original string and copies the valid half-open byte range into
a separate owned string. Require `start <= end <= text.len()` and both
endpoints on scalar boundaries. Zero and the byte length are valid endpoints.
In `Aé`, `slice(1, 3)` gives `Some("é")` and `slice(1, 2)` gives `None`.
A valid empty range gives `Some("")`. Invalid ranges return `None` before
allocating. The method requires the alloc layer, and heap exhaustion follows
the existing allocation trap behavior.

## Borrowed substring views

`text.view(start, end)` returns `(borrow string)?` for a checked half-open
UTF-8 byte range. Call it on a stable string binding, borrowed parameter,
or supported field or indexed place rooted in a binding. The range rules
are the same as for `slice`. A reversed range, out-of-bounds endpoint, or endpoint inside a scalar
returns `None`. Empty ranges at scalar boundaries are valid.

```memobits
fn is_city_header(field: borrow string) -> bool {
    field.len() == 4 && field.starts_with("city")
}

test fn city_column() {
    let row := "name,city";
    match row.view(5, 9) {
        Some(field) => assert(is_city_header(field)),
        None => assert(false),
    }
}
```

The view descriptor holds a byte address into the source and the range
length. The bytes stay where they are. Wasm puts the descriptor in the
creating function's frame, so `view` can run with `[build] alloc = false`.
Read-only string operations on the result use offsets relative to the
view. Pass it to a direct internal `borrow string` parameter when a
helper needs to read the field.

The local optional and any reference extracted from it keep a read loan
on the source. While the loan is live, the source cannot be moved or
mutated. The loan can end at the last use, after which a mutable source
can be changed again. A declaration can hold the optional in an
immutable local and consume it in a match. Function signatures allow borrowed
String Option chains when they declare a `from` source; other borrowed result
types remain unsupported.

### Returned view contract

The initial returned-view form is explicitly tied to one named input:

```memobits
fn first_word(text: borrow string) -> (borrow string)? from text {
    text.view(0, text.len())
}
```

`from text` identifies the only input whose owner may back the returned view.
Supported functions take `text` as a `borrow string` or `share string`
parameter, return `(borrow string)?`, and return a view derived from that
parameter. Direct and function-value calls, local Option bindings, call chains,
explicit early returns, and `if`/`match` result joins are supported. Returning a view from a different
parameter is rejected. A missing `from` clause never infers a source.

At the call site, the result carries a read loan of the actual argument passed
to `text`. That loan begins with the call and remains live through the last use
of the optional or extracted view. Moving or mutating the source during that
interval is rejected by the normal loan checks. When the actual argument is a
borrow/share handle, the returned loan is tied to the handle's original owner.

The returned descriptor lives in caller-owned frame storage. The internal Wasm
ABI passes a hidden pointer, and the callee copies the descriptor out before it
returns while preserving the data pointer into the original string. A library
Component export may expose this exact result as WIT `option<string>`: its
adapter copies the view into owned canonical result storage before returning,
then releases that storage through `post-return`. See the
[Component example](../../../examples/topics/component/README.md) for the
manifest and the boundary test. Binary package core Wasm calls preserve this
shape, including nested Option chains, with versioned source and depth metadata
and rehome the descriptor into the caller's original String before cleaning
callee temporaries; see the
[binary package example](../../../examples/apps/binary-package/README.md).
One borrowed Option can be nested through user-defined record fields and
custom enum variant payloads in source and core Wasm. WIT Components support
record fields and fixed arrays with multiple borrowed Options. Binary package
ABI v11 carries record results and fixed arrays of borrowed Option chains
through Wasmi and Wasmtime. Component enum results can carry borrowed Option
chains in variant payloads; binary package enum mappings and untyped raw Wasm
borrowed-result conventions remain unsupported.

[Runnable text guide](../../../examples/guide/src/text.mb) ·
[Core-only example](../../../examples/topics/core-only/README.md)

## Strict validation of fixed bytes

`bytes.validate_utf8(length)` borrows a fixed `array<u8, N>`. It takes an `i32` logical length and returns
`i32 ! Utf8Error`. Success gives the number of Unicode scalars.
`Utf8Error` derives from `Error` and adds an `offset: i32?` field,
using the codes and offsets below. The compiler infers the bound from the
receiver. Wasm checks the length before any byte load and validates without
allocating or changing the input. The guest validator uses this operation
for its boundary and malformed-byte fixtures.

## Borrowed text from fixed bytes

`bytes.view_str(start, end)` lends the half-open range `[start, end)` of a
fixed `array<u8, N>` as a `(borrow string)?` without copying or allocating, so
it works with `[build] alloc = false`. It is `None` when `start > end`, when
`end > N`, or when the range is not strictly valid UTF-8; an empty range is
`Some("")`. The receiver must be a stable named local or reference, and the
array cannot be written while the view is live (the same loan rules as
`string.view`). The IR reuses `StringView` with a byte-array source; the backend
checks the bounds and validates the range with the same validator as
`validate_utf8`. A view cannot be returned from a function yet. Use it with the
alloc-free `read_into` / `read_line_into` host imports.

## Fallible construction from fixed bytes

`bytes.to_utf8_string(length)` returns `string ! Utf8Error` from
the logical prefix of a fixed byte array. The method sits alongside
`validate_utf8` on the byte receiver. The `to` spelling reflects that it
borrows the input and makes an owned copy. The length is an `i32` and the
receiver supplies the bound. This matches
the [guest validator](../../../examples/apps/utf8-validator/README.md)
and keeps the caller's fixed buffer available on either outcome. Success
copies exactly the validated prefix into private String storage. Padding
is ignored, embedded NUL is preserved, and a zero-length prefix yields
empty text.

Rust's `String::from_utf8` takes ownership of a `Vec<u8>` and can reuse its
allocation. A Memobits fixed array has a different layout and no transferable
String allocation. Borrowing the fixed input and copying the prefix gives
the owned result without consuming the buffer. Replacement-character
decoding is outside this strict constructor.
[Rust String::from_utf8](https://doc.rust-lang.org/std/string/struct.String.html#method.from_utf8)

### Outcomes and offsets

Use an internal `string ! Utf8Error` with the validator's error
shape, a derived error carrying `offset: i32?`. Validate the length
before indexing and report the first failing byte. Offsets are zero-based
within the logical prefix.

| Input prefix or length | Outcome |
| --- | --- |
| `[195, 169, 0]`, length 3 | `Ok` with exactly these three UTF-8 bytes |
| Any buffer, length 0 | `Ok` with empty text |
| Length below 0 or above the fixed bound | Code 1, no offset |
| `[128]`, length 1 | Code 2, invalid lead at offset 0 |
| `[195]`, length 1 | Code 3, first missing byte at offset 1 |
| `[226, 65]`, length 2 | Code 4, invalid continuation at offset 1 |

Use the validator's lead-specific ranges for overlong sequences, surrogates
and values above U+10FFFF. A present invalid byte takes precedence over a
later missing byte. Perform the complete validation before requesting heap
storage. Allocation failure then follows the existing guest heap trap and
instance-discard behavior. `Err(Utf8Error)` represents length or encoding
failure. No descriptor is published on allocation failure.
[Heap foundation](../owned-heap-foundation.md)

### Compiler prerequisite and implementation order

This internal function with a scalar entry exercises the supported static
case with the application entry ABI left scalar.

```mb
fn construct() -> string ! Error { Ok("é") }

fn main() -> i32 {
    match construct() { Ok(text) => if text.len() == 2 { 0 } else { 1 }, Err(_) => 2 }
}
```

The static case uses the private String descriptor layout in `Ok` and
the existing aggregate return and extraction paths. The descriptor's
allocation field stays zero. Replacing the body with
`let text := "é".concat("!"); Ok(text)` transfers a heap owner through
the same internal ABI to the immediate consuming match. The application
outcome ABI continues to require a primitive success payload.
[Wasm member layout](../../../crates/memobits-wasm/src/lib.rs) ·
[Heap String IR validation](../../../crates/memobits-ir/src/lib.rs)

1. Implemented internal `string ! E` for static success descriptors,
   including construction, return, receipt and consuming match. A String
   local or internal call result can be used when heap provenance is absent.
   Container placements for heap-backed `string ! E` are now supported where
   the owner-transport rules admit them (including Lists, arrays, tuples and
   enum payloads). Aggregate external signatures and application entries with
   non-primitive success payloads remain gated by the experimental ABI.
2. Implemented same-function heap `Ok` with an immediate consuming match.
   The IR validator requires a named String moved into `Ok`, a Result
   binding, and the very next operation to match that binding. Both arms
   must be explicit and the success arm must bind the String. Packing clears
   the original owner's allocation field. Extraction transfers ownership to
   the arm binding, whose normal-exit cleanup releases or moves it exactly
   once. Tests cover early arm returns and repeated reuse.
3. Implemented ownership transfer across direct internal Result returns.
   The callee packs its String local before lexical cleanup and returns the
   descriptor in the caller's aggregate result cell. The caller immediately
   matches it or binds it and then immediately matches it. Any call to a
   function that can return a heap `Ok` needs explicit `Ok(value)` and
   `Err` arms, including calls that take a static or error path at runtime.
   Argument cleanup may run before the match. Unconsumed results, borrowed
   matches, wildcard discards and forwarding a Result without matching it
   remain gated.
4. The private Wasm allocator now copies byte ranges into a new String
   descriptor. Production concat supplies both ranges from its live
   String inputs. A constructor can supply its logical prefix and an
   empty second range.
5. Implemented the compiler-provided prefix validator and typed error.
   It borrows the input, checks the inferred bound, and reports the
   first malformed or missing byte without allocating.
6. Implemented `to_utf8_string` using the same private validator and
   byte-range allocator. Invalid prefixes return the typed error before
   allocation. A valid prefix is copied directly into the `Ok` descriptor.
   Immediately match the Result with explicit `Ok(value)` and `Err` arms,
   or return it directly from an internal function whose callers do so.

Run the executable slices from source and as standalone Wasm with a
primitive self-checking entry. Verify exact bytes and scalar reads, all
validator error classes and offsets, success and error arms, repeated
same-instance reuse, and a forced heap-growth failure on valid input.
Under the same memory limit, invalid bytes must still return their
validation error.

## Later String optimization

After the first executable slice, evaluate `smol_str`, `compact_str`,
`smartstring`, `arcstr`, `ecow`, `lasso`, and `string-interner` as design
references from a local note. Compare promising approaches against the
initial representation with representative workloads, measuring allocations
and runtime while preserving owned moves, borrow rules, and valid UTF-8.
