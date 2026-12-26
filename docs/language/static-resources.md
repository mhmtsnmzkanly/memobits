# Static resources

A file-backed module can use `embed_bytes("assets/file.bin")` or
`embed_text("assets/config.json")`. The argument must be a string literal.
Paths are relative to the directory containing the declaring package's
manifest, including for source dependencies. Use forward slashes and relative
components. Absolute paths, parent components, backslashes and colons are
rejected. Symlinks must resolve inside that package directory. The package
lockfile cannot be embedded because its digest would include itself.

`embed_bytes` returns an immutable `EmbeddedBytes` value with `len()` and
`byte_at(index)` queries. The last returns an optional byte.
`embed_text` validates UTF-8 during compilation and returns a string.
Both accept empty files. Individual files may contain up to 64 MiB.

The compiler reads resources on each compilation and pools identical static
content in the Wasm data segment. The resulting module needs no source files
or host filesystem permission. Resource contents are visible to anyone with
the Wasm artifact, so do not embed secrets. Virtual compiler modules cannot
read resources.

See the runnable [binary](../../examples/apps/embedded-image/README.md) and
[text](../../examples/apps/embedded-config/README.md) projects.

## Range transfers

Select the full image with `let view := EmbeddedByteView::all(image);`.
A relative `view.slice(0, 8)` returns an optional range. A checked range can
copy to a caller-owned array with `view.copy_to(image, buffer.share(), 0)`.
The view stores offsets and takes the resource handle on each call.
A different resource of sufficient length selects its bytes at those offsets.
See [byte I/O](../../crates/memobits-core/byte-io.md) and
[PNG output](../compiler/tools/png/src/main.mb). Only output needs
a console grant. Reading the embedded content needs no runtime service.

## Access and lifetime

A source binding or import named `embed_text` or `embed_bytes` takes precedence.
The intrinsics run in project resolution before type checking. A runtime path,
named arguments and type arguments are rejected. Standalone syntax analysis
does not load assets. Rebuild after changing a resource. Each build reads the
declaring package again. The compiler verifies the opened file path on Linux
(via procfs), macOS and Windows and fails closed if verification is unavailable.

A binary value is an opaque, copyable handle to a static descriptor in the
current Wasm instance. Pass it by value to internal functions. The bytes
remain valid until that instance is discarded. `len() -> u32` counts bytes.
`byte_at(offset: u32) -> u8?` returns None at and beyond the end. Index writes,
numeric casts, conversion to string, and sharing the backing storage are
unavailable. Handles have no external ABI. Aggregate storage and explicit
reference parameters for this type are outside the supported subset.

Text starts with the same immutable storage as a string literal. A mutable
local can append to its own string through normal string allocation rules.
The operation leaves the static bytes and every other occurrence unchanged.
No runtime filesystem, resource catalog or decompression service is involved.
See [tests](../../crates/memobits-cli/tests/embedded_resources.rs) for the
empty file, invalid UTF-8, repeated 2 MiB asset and ownership cases.

When a lock is present, a change of resource contents invalidates the
[source digest](package-dependencies.md). Refresh it with `mb lock`.
Like other locked source inputs, resources in tests and unreachable modules
participate in the lock. Normal unlocked builds load reachable modules only.
