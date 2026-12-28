# Artifact header and locator

The compiler writes a postcard header inside Wasm and a JSON locator
beside it. Both use format v2. The [codec](../../crates/memobits-package-abi/src/artifact.rs)
checks that the locator matches the artifact. The CLI and
[standalone runner](../../crates/memobits-runner/src/lib.rs) share the loader.

| Output | Files to distribute |
| --- | --- |
| Self-contained Core | Wasm. The generated JSON is optional at runtime. |
| Core with external dependencies | Wasm, JSON and the complete `.wasm.dependencies/` directory |
| Component | Wasm for execution. Keep WIT for consumers and JSON for inspection. |

A locator must match whenever present. The loader checks the artifact
digest before instantiation. Host requests live in the header. The runner
fixes grants at startup. Entry, package, outcome and trap metadata have
[independent versions](../compatibility.md#independent-versions).

## Wire contract

The outer module or component has one `memobits.artifact` custom section.
A nested module's header belongs only to that module. The first byte is 2.
The rest is a postcard tuple in the following order.

1. Package identity (name, optional version).
2. Kind (application, library or tests, in that order).
3. Host name and optional entry definition. Only applications carry an entry.
4. Allocator (growable, or fixed with optional page count) and stack bytes.
5. Required permissions, then optional permissions. Each list is sorted
   and unique and they have no common elements.
6. Linked dependencies sorted by package key (`name` or `name@version`).
   Each has its package identity, 32 SHA-256 bytes and an external flag.
7. Direct dependency aliases in sorted order mapped to resolved memory models
   (internal then isolated). JSON uses lowercase names.

Reject duplicate sections, payloads larger than 1 MiB, unsupported versions,
noncanonical encodings, trailing bytes, invalid identities and inconsistent
policy. Paths and URLs stay out of the header. Any incompatible schema or
field-order change requires a new version.

## Reading the JSON locator

- `format_version` is 2. See [upgrade steps](../compatibility.md#upgrade-procedure)
  before rebuilding older artifacts.
- `module` describes the output file.
- `dependencies` lists linked Core libraries. A bundled library has a null
  path. The outer Component has an empty list because it embeds the instances.
- `dependency_memory` maps direct aliases to `internal` or `isolated`.
  It includes internal source packages even when no separate file exists.
  See [dependency memory](package-dependencies.md#dependency-memory).

Each location has `package`, `path` and lowercase hexadecimal `sha256`. Hash
the final Wasm bytes including the header. Paths are relative to the
locator. For non-UTF-8 names and the reserved prefix `~hex-`, encode the
native filename bytes as lowercase hex after `~hex-`. Limit the resulting
filename to 255 UTF-8 bytes and the locator to 16 MiB. Readers accept
omitted optional paths and versions as null. External dependencies follow
the `<file>.wasm.dependencies/dependency-0000.wasm` convention,
numbered in external package order. No permissions appear in JSON.

The codec checks the locator against the expected filename, header and
module digest. The loader must validate Wasm, check actual dependency
bytes, reject path substitutions and apply permission checks before
instantiation. Hashes alone establish no publisher identity. A requested
capability needs a separate runner grant. Grants are fixed at startup.

## Native provider v1

The [native provider](../../crates/memobits-host/src/lib.rs) negotiates
version 1 with the runner before linking. An unsupported provider version
fails at startup. The provider version is independent of the postcard,
locator and package ABI versions.

| Console request | Runner allows console | Runner denies console |
| --- | --- | --- |
| Absent | No imports | No imports |
| Required | Console available | Startup fails |
| Optional | Console available | Query returns false and direct I/O traps |

The runner keeps the negotiated snapshot for one execution. A read-only
`Grants::granted` query lets an embedder inspect the decision. The existing
`Permission::console()` exposes the same decision to guest code. Keep this
typed query so a program cannot enumerate unrelated provider configuration.
Generated optional wrappers return a permission error before attempting I/O.

The `args` and `env` requests carry no values or names. The runner builds
the snapshot at launch. This includes any explicit `--allow-cwd NAME`
alias. No working directory is serialized into the header. Compile-time
[static files](static-resources.md) occupy guest data and add no runtime
permission. Both modules expose `granted`, `get_len` and
`get_copy`. Only `memobits:args` exposes `count`. Length uses an index
or a UTF-8 key pointer and byte length. A missing value returns -1.
Copy repeats the lookup with the same inputs followed by destination
pointer and exact length. Nested calls have no shared pending result.

The `http` request enables `memobits:http`. The `granted` query returns
i32. `start`, `poll`, `close` and `body_len` each map one i32 to one i32.
`body_copy` accepts the handle, destination pointer and exact length as
i32 values. Handles and destinations are runtime state outside the header.

The `custom` request covers `memobits:custom` imports. The Wasm function
types are authoritative for linking. The `granted` query takes no arguments
and returns i32. The [SDK](../../crates/memobits-runner/README.md) rejects
conflicting signatures across linked modules before running start functions.

The native modules `memobits:wall`, `memobits:monotonic` and
`memobits:random` each expose a no-argument i32 `granted` query.
`unix_ms` and `elapsed_ns` return i64. `next_u32` returns all 32 bits
through an i32 result. These imports require no guest memory.

The file services use named grants. `fs_read` supports snapshot length
and copy operations. `fs_write` covers `create`, `delete`, `move` and
`rename`. Each needs the corresponding [file mapping](../../crates/memobits-cli/README.md#file-grants).
See the [operation signatures](../../crates/memobits-host/src/wit.rs)
and [file tests](../../crates/memobits-cli/tests/file_grants.rs).

Check each linked record against the dependency bytes. A library header,
when present, must agree with its package identity and kind. A dual-purpose
project can carry application requests even when the library has no host
imports. Those requests grant nothing. Before any linked module starts,
both engines check every dependency importing a native service against its own CLI
library header and the root's effective policy. Missing declarations and
missing required grants fail. An optional import can use the root's denied
stubs only when the root requested that service. Older libraries without headers
remain usable for host-independent code. See the
[runner tests](../../crates/memobits-runner/tests/standalone.rs).

## Instance-local owners

`mb build --lib --core --session` emits a trusted Core library with
`memobits.session.interface` v1 in place of `memobits.package.interface`.
It requires an import-free module. The UTF-8 JSON section lists aliases
and signatures. A record owner carries a module-local numeric type ID,
its inline byte size and alignment. No field paths or collection storage
are published. Owner IDs are meaningful only in the compiled module.
The adapter may never reuse an owner in another instance, even if the
module bytes match. The [session contract](../../crates/memobits-runner/web/state-session.md)
describes access modes, disposal and transfer limits.

## Generated WIT

For lists of public records, the generated WIT shares record declarations
in `row-types`. Each exported type interface and the world use those
declarations so nested field names resolve when the file is parsed alone.

Building a Component writes a sibling `.wit` containing the decoded world
and the interface packages it references. The runner reads the executable.
The WIT file is for consumers and tooling. A Core build publishes Wasm
and JSON, plus sidecars for external libraries. Switching a destination
to Core removes its generated WIT after verifying the previous world.
A modified generated WIT blocks replacement. Rebuilding Core over Core
leaves an unrelated WIT file alone.

Use one writer per destination. For a self-contained build with no existing
dependency directory, the CLI preserves files and modification times when
the Wasm, JSON locator and any required WIT already match. Missing generated
companions are restored. When installing files, the CLI stages them in a new
sibling directory, checks the destination again and journals backup and install
renames. A failed installation reverses completed moves. If restoration
itself fails, the CLI reports the original failure and the recovery directory.
Keep that directory until you reconcile the output and remaining backups.
A cleanup failure after installation is reported separately. Filesystem
metadata checks cannot exclude competing writers or guarantee crash
recovery. Readers may see intermediate states during the sequence.
