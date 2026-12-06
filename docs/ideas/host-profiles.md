# Host profiles in project.toml

> **Historical proposal — not the current manifest schema.** This document
> describes a possible future profile layout. The current CLI uses top-level
> `[host] profile = "cli"` and `[[host.imports]]`, plus `[build]` settings; see
> the [project manifest reference](../../crates/memobits-project/README.md).
> No migration to this proposal has been scheduled.

## Project-wide settings

| Table | Fields and purpose |
| --- | --- |
| `[package]` | `name`, `version`, and `src`. All profiles use the same source root, which defaults to `./src`. |
| `[prelude]` | Short names made available to source code without an explicit `use`. An entry such as `Point = "geometry::Point"` can refer to a module in the project's own source tree. Its target should resolve consistently across profiles. Use an explicit import in a host-specific module for names that only that module needs. |
| `[dependencies.<name>]` | Shared package declarations. Retain `type` (`source` or `binary`), `src`, required `import`, and optional `external` (default `false`). An empty `import` list selects all public exports. These package declarations exist in the current manifest; local source and binary package linking is implemented and documented in [package dependencies](../language/package-dependencies.md). |

A host-independent library can be built once and reused by profiles that
accept the same artifact and external interface. Produce separate artifacts
when the consumers require different formats or interfaces, such as Core
Wasm exports and a WIT interface. Add host-specific dependency tables only
when a concrete profile needs a different dependency.

## Profile settings

| Location under `host.<name>` | Purpose |
| --- | --- |
| `entry` | Source function used as the application entry. A library target uses the profile's exports. |
| `imports` | Array of typed host imports. Each declaration supplies `module`, `name`, `params`, and `result`. The compiler uses the declaration to check source externs, and the runner uses it to authorize and link imports. |
| `exports` | Map from external names to public source functions. |
| `allocator` | Enables the guest heap allocator and heap-backed operations such as lists and string concatenation. Default `true`, following the current allocation setting. The allocator operates within Wasm linear memory. |
| `stack_size` | Guest stack reservation in bytes. Carry forward the current default of 1 MiB and validation of 16-byte multiples from 4096 through 268435456 bytes. |
| `max_memory_bytes` | Upper bound on total Wasm linear memory in bytes, including the stack, static data, and available heap. |
| `component.enabled` | Selects a WebAssembly Component with a typed external interface when `true`. A missing Component table or `enabled = false` selects Core Wasm. The table belongs to the selected host profile, for example `[host.cli.component]`. |

The compiler calculates the required initial memory, including the stack,
static data, runtime bookkeeping and required layout padding. If the declared
`max_memory_bytes` cannot accommodate the initial memory, compilation fails
with a diagnostic showing the required and configured byte counts. Account
for Wasm page granularity when calculating and enforcing the limit. The
precise validation rule for a limit that falls between page boundaries
remains to be specified.

The [example manifest](examples/project.toml) shows one profile, a typed
console import, a 1 MiB stack reservation and a 16 MiB total memory limit.
The memory limit in the example is illustrative.

## Profile selection and migration

With one profile, commands that need a profile select it automatically.
With multiple profiles, require an explicit selection such as `--host cli`.
The profile name replaces the old `[host] profile` field. Project metadata,
prelude mappings and dependency declarations remain shared.

| Current manifest or CLI setting | New location |
| --- | --- |
| `[package].entry` | `[host.<name>].entry` |
| `[export]` | `[host.<name>.exports]` |
| `[host].profile` | The `<name>` in `[host.<name>]` |
| `[[host.imports]]` | `[[host.<name>.imports]]` |
| `[build].alloc` | `[host.<name>].allocator` |
| `[build].stack_size` | `[host.<name>].stack_size` |
| `mb build --component` | `[host.<name>.component].enabled` selects the format in the new manifest. The selected profile supplies the format. |

Migrate the checked-in project manifests, test fixture manifests, and
documentation examples in the same change that introduces the new reader.
The new reader accepts the profile schema exclusively and rejects legacy
field locations. It does not infer a profile from legacy settings or merge
the two layouts. Verification should cover rejection of the old schema and
the normal build, check, run, and test paths with migrated manifests.

`max_memory_bytes` is a new field. Fuel remains a per-invocation CLI option.
A profile-level fuel default, a separately configured initial memory size,
and host-specific dependencies can be considered when concrete use cases
require them.
