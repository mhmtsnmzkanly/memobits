# memobits-project

Parses project manifests and inventories module candidates without reading,
executing, or compiling source files. The default manifest is `project.toml`;
`Project::load` accepts another manifest path (relative to its directory argument,
or absolute). Relative source paths resolve against the selected manifest.

The [host profile manifest design](../../docs/design/host-profiles.md) describes
the next schema. The examples below use the schema accepted by the current CLI.

```toml
[package]
name = "example"
version = "0.1.0" # optional metadata, not yet semver-validated
entry = "main::run" # optional for libraries with exports
src = "./src" # optional; default shown

[export]
PublicName = "geometry::internal_name"

[prelude]
Point = "geometry::Point"

[build]
stack_size = 1048576 # optional bytes; default shown (1 MiB)
alloc = true # optional; default shown; false removes the allocator and heap

[dependencies.geometry]
type = "binary" # source or binary
src = "./geometry.wasm"
import = [] # mandatory; empty selects all public exports
external = false # optional; default shown
```

`[build].stack_size` is the size of the stack in bytes. It must be a multiple of
16 between 4096 and 268435456 (256 MiB); other values are rejected (PE007 in
`mb`), and unknown `[build]` keys are rejected like other unknown fields.
`[build].alloc` (default `true`) selects whether the guest allocator and heap are
part of the build; see `Manifest::alloc`. With `alloc = false`, importing from the
`alloc` module and heap-producing string operations are compile errors that name
the setting. It is independent of `[host] profile`.
An entry or at least one export is required. Unknown fields are rejected.
`[package].src` is the initial schema placement of the accepted source-root
setting. Export and prelude keys are ASCII identifiers, with `::`-separated
identifier targets. Dependency `type`, `src`, and `import` are mandatory.
Source locations are retained as strings; the crate does not access dependencies.

`src/math/vector.mb` maps to `math::vector`; `mod.mb` has no special meaning.
Candidates sort by module name. Paths are canonical absolute paths; symlink
entries inside the source tree are rejected to prevent loops and aliases.
Non-`.mb` files are ignored. Directories may contain non-module assets; only
paths leading to a `.mb` file must have identifier components.

This initial layer does not resolve definitions, prove exports public, select
reachable modules, fetch dependencies, validate source-package manifests, detect
package dependency cycles, or build artifacts. Missing definition targets are
therefore left for name resolution. Discovery includes unreachable candidates,
without implying that every candidate will be compiled.
