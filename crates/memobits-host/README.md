# memobits-host

Native host operations for [the runner](../memobits-runner/src/lib.rs).
This crate uses rustix for descriptor-relative file access on Unix. It has no compiler or
engine dependency and contains no embedded guest source.

The runner selects grants once at startup. The [runtime](../memobits-runtime/README.md)
checks engine types, links imports and supplies borrowed guest memory.
The [console provider](src/console.rs) checks physical import names and
arities, validates byte ranges and performs native I/O. A denied optional
console has a false permission query and trapping I/O stubs.

A single [Core declaration](../memobits-core/src/host.rs) may require
multiple physical calls. For `read_line`, each execution shares one
`PendingLine` between its length and copy callbacks. The copy consumes
the pending bytes even on failure. Starting a replacement read discards
the previous line, including when the replacement fails UTF-8 validation.
`read_line_into` checks complete buffered lines before copying directly.
Fragmented lines use fallible temporary storage with room for a split CRLF.
An oversized line is consumed without modifying the destination. A read
returns at the first EOF. Console input can block while waiting for data
or draining a line. The signed byte count limits representable input
without imposing a short timeout or a small per-line quota.

Input and output streams remain the
process's stdin, stdout and stderr. Terminal detection checks each stream
independently. Text output validates the entire slice before writing.
Raw output preserves byte values and can be buffered. Use redirected
stdout for binary data, since a native terminal may reject non-UTF-8
sequences. A failed write may already have delivered a prefix.

The [file provider](src/files.rs) separates named input snapshots from
one-shot output targets. On Unix it opens the trusted parent directory and
uses its descriptor with `NOFOLLOW`. On Windows it uses the canonical
parent, rejects input reparse points and requires exclusive creation.
Other platforms reject file grants. Cloned hosts share the output budget.

## Scripted samples

The [sample providers](src/samples.rs) use the system wall clock, an
`Instant` for elapsed time and `getrandom` for native random values.
For repeatable tests, construct `Samples` using `Access::Granted(Source::script(values))`
for each selected service. Supply nonnegative, nondecreasing elapsed
times. Clones share each cursor. Exhaustion traps and never draws from
a live source. Create fresh scripts to replay the same sequence.
See the [cross-engine test](../memobits-runner/tests/standalone.rs).

Run from the workspace root.

```sh
cargo test --locked -p memobits-host
cargo test --locked -p memobits-cli --test host_capability_cli --test host_text_io_cli
```

The [input provider](src/inputs.rs) reads immutable argument and environment
snapshots supplied by the [runner](../memobits-runner/src/launch.rs).
Lookup and copy each take the key, so calls can interleave across modules.
