# Core capability review

Core operations use guest memory and do not require a host service. The
[standard operations reference](builtins-and-stdlib.md) and
[feature inventory](feature-inventory.md) describe the supported surface.

| Area | Existing support | Boundaries |
| --- | --- | --- |
| Collections | Lists, arrays, queues, sets and maps, including custom keys | Collection policies and ownership are documented in [collections](../../crates/memobits-core/collections.md). |
| Iteration and search | Loop traversal, collection membership, array index search and byte search | Byte search returns an offset relative to the view. |
| Text | Strings, text operations and Unicode handling | Use byte views for binary data; arbitrary bytes need not be UTF-8. |
| Bytes | Checked views and relative subviews, byte search, endian cursor reads and writes | Fixed-size arrays; failed transfers preserve position and data. See [byte I/O](../../crates/memobits-core/byte-io.md). |
| Numbers and math | Checked arithmetic, integer bit operations and [portable math and fixed decimals](../development/numerics.md) | Conversions and overflow follow the [language rules](rules.md). |
| Errors | Option and result values, matching and propagation | Callers handle absent values and errors explicitly. |
| Data processing | Composable functions, collections and byte operations | No general serialization format is supplied by byte I/O. |

The Rust [slice API](https://doc.rust-lang.org/core/primitive.slice.html)
informed the choice of checked subranges and empty-range behavior.
[Rust integer operations](https://doc.rust-lang.org/core/primitive.u32.html)
and [byteorder](https://docs.rs/byteorder/latest/byteorder/) provide reference
points for fixed-width endian conversions. Memobits uses explicit endianness
and checked cursor transfers so wire formats remain independent of the host.
Further collection algorithms and serialization formats should be driven
by concrete programs and measured against their ownership and allocation costs.

## Shared source algorithms

The [portable package](../../crates/memobits-core/portable/README.md) ships
algorithms, numeric types, parsers and data structures listed in its
[export manifest](../../crates/memobits-core/portable/project.toml). Applications select the package
explicitly. Its algorithms use ordinary checked Memobits code. This keeps
the ownership and specialization rules shared with applications.

| Program | Replaced or exercised | Contract |
| --- | --- | --- |
| [Sensor report](../../examples/apps/collection-report/src/main.mb) | Local loops for selecting, ordering and mapping records | `filter` consumes a list and compacts it in place. `stable_sort` compares borrowed elements. Ties preserve submission order. |
| [Reading parser](../../examples/apps/reading-parser/src/main.mb) | Per-digit checked multiplication and addition | `decimal_i32` accepts leading zeros and distinguishes a missing digit from overflow by code and byte offset. |
| [Configuration](../../examples/apps/embedded-config/src/main.mb) | Local whitespace, token and number readers | `unsigned_i32` checks the JSON leading-zero rule, then shares the decimal scanner. The caller checks delimiters. |
| [JSON labels](../../crates/memobits-core/portable/src/json.mb) | Escaping, decoding and rejoining labels | `quote` and `quoted_string` round-trip controls and Unicode scalars including paired surrogate escapes. Invalid sequences fail. No normalization is performed. |
| [Outcome tests](../../crates/memobits-core/portable/src/outcomes.mb) | Repeated matches to transform successful values or errors | Only the selected callback runs. Payloads move. An error passed to `option_to_result` is evaluated eagerly. |
| [PID robot](../../examples/apps/pid-robot/src/math.mb) | Sixteen Newton iterations for nonnegative square roots | The controller retains its nonpositive input policy. The Core square root uses the Wasm instruction at the original width. |
| [PNG transfer](../compiler/tools/png/src/main.mb) | Repeated optional reads into a caller buffer | A checked view copies the entire selected range or leaves the array untouched. Only the host adapter writes the bytes. |

Rust [slice partition points](https://doc.rust-lang.org/core/primitive.slice.html#method.partition_point)
and Go [binary search with a comparator](https://pkg.go.dev/slices#BinarySearchFunc)
informed the duplicate policy. `lower_bound` returns an insertion index,
while `binary_search` returns the first equal position or absence.
[Rust ties-to-even rounding](https://doc.rust-lang.org/std/primitive.f64.html#method.round_ties_even)
is a reference for `nearest`. The [JSON specification](https://www.rfc-editor.org/rfc/rfc8259)
defines whitespace and escapes. The [streaming API](../development/json-stream.md)
adds complete-document validation and bounded output to the token helpers.
[Core applications](../development/core.md) combine that API with typed
binary fields, key policies, UTC and recoverable errors.

Traversal is scoped to calls. Stateful borrowing iterators, a general JSON
document tree and a binary schema framework remain open. Infallible List
and string operations can trap on exhaustion. Use `try_push_str` for
recoverable text growth. Fixed array transfers need no heap.
See the [fixed heap workload](../../crates/memobits-cli/tests/fixtures/portable/owned_stress.mb)
for repeated consumption and cleanup of records with owned strings.

## Design choices and examples

[Rust core](https://doc.rust-lang.org/core/) and
[std](https://doc.rust-lang.org/std/) illustrate the value of separating
portable operations and platform services. Memobits includes owned
collections in Core. The allocator policy remains a build choice.
[Rust binary inclusion](https://doc.rust-lang.org/std/macro.include_bytes.html)
and [text inclusion](https://doc.rust-lang.org/std/macro.include_str.html)
resolve relative to the source file. Memobits uses one package root and
checks the opened handle. [AssemblyScript memory.data](https://www.assemblyscript.org/stdlib/globals.html)
places data in linear memory and returns an address. Memobits keeps the
address private. The web host obtains a fresh buffer on every transfer
because [memory growth](https://developer.mozilla.org/en-US/docs/WebAssembly/Reference/JavaScript_interface/Memory/grow)
can detach an old view.

| Need | Earlier code or requirement | Current operation and evidence |
| --- | --- | --- |
| Parse a framed subsection | Track absolute offsets, validate both additions, then construct a new window | `view.slice(1, 3)` validates relative endpoints before addition. `view.is_empty()` replaces `view.len() == 0`. See [boundary tests](../../examples/guide/src/byte_io_examples.mb). |
| Read a static image | Transcribe an array or arrange a host transfer | `embed_bytes("assets/pixel.png").byte_at(0)` checks one byte. See [PNG](../../examples/apps/embedded-image/README.md). |
| Ship a fixed configuration | Escape JSON inside the source or obtain a named file grant | `embed_text("assets/config.json")` checks UTF-8 during resolution. See [configuration](../../examples/apps/embedded-config/README.md). |
| Pass the launch directory | Have the parent process populate an environment key | `--allow-cwd WORKDIR` supplies a single named snapshot. See [native tests](../../crates/memobits-cli/tests/process_inputs.rs). |

List and Queue retain their existing allocation and cleanup paths.
The [sorting and iteration inventory](../compiler/core.md) records the
remaining ordering, lifetime and allocation decisions. The packet example
needs a bounded byte range. It requires neither a stateful iterator nor
a new serialization framework.

### Unicode source package

[Unicode 17](../../crates/memobits-core/unicode/README.md) supplies
`next_grapheme`, `grapheme_count`, `nfc`, `nfd`, `nfkc`, `nfkd`,
`try_lowercase`, `try_uppercase`, `try_case_fold` and `try_turkic_fold`
as an opt-in dependency. The [client](../../benchmarks/unicode-client/src/main.mb)
uses byte offsets and explicit normalization. Built-in comparisons are unchanged.
