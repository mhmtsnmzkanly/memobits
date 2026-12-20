# memobits-host

Native host operations for [the runner](../memobits-runner/src/lib.rs).
This crate uses only the Rust standard library. It has no compiler or
engine dependency and contains no embedded guest source.

The runner selects grants once at startup. The [runtime](../memobits-runtime/README.md)
checks engine types, links imports and supplies borrowed guest memory.
The [console provider](src/console.rs) checks physical import names and
arities, validates byte ranges and performs native I/O. A denied optional
console has a false permission query and trapping I/O stubs.

A single [Core declaration](../memobits-core/src/host.rs) may require
multiple physical calls. For `read_line`, each execution shares one
`PendingLine` between its length and copy callbacks. The copy consumes
the pending bytes even on failure. Input and output streams remain the
process's stdin, stdout and stderr. Terminal detection checks each stream
independently. Text output validates the entire slice before writing.
Raw output preserves byte values and can be buffered. Use redirected
stdout for binary data, since a native terminal may reject non-UTF-8
sequences. A failed write may already have delivered a prefix.

Run from the workspace root.

```sh
cargo test --locked -p memobits-host
cargo test --locked -p memobits-cli --test host_capability_cli --test host_text_io_cli
```

The [input provider](src/inputs.rs) reads immutable argument and environment
snapshots supplied by the [runner](../memobits-runner/src/launch.rs).
Lookup and copy each take the key, so calls can interleave across modules.
