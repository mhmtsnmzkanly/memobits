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
| Numbers and math | Fixed-width numeric types, integer bit operations and checked arithmetic | Conversions and overflow follow the [language rules](rules.md). |
| Errors | Option and result values, matching and propagation | Callers handle absent values and errors explicitly. |
| Data processing | Composable functions, collections and byte operations | No general serialization format is supplied by byte I/O. |

The Rust [slice API](https://doc.rust-lang.org/core/primitive.slice.html)
informed the choice of checked subranges and empty-range behavior.
[Rust integer operations](https://doc.rust-lang.org/core/primitive.u32.html)
and [byteorder](https://docs.rs/byteorder/latest/byteorder/) provide reference
points for fixed-width endian conversions. Memobits uses explicit endianness
and checked cursor transfers so wire formats remain independent of the host.
Additional collection algorithms and serialization formats should be driven
by concrete programs and measured against their ownership and allocation costs.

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
