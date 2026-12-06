# memobits-project

Parses project manifests and inventories module candidates without reading,
executing, or compiling source files. The default manifest is `project.toml`;
`Project::load` accepts another manifest path (relative to its directory argument,
or absolute). Relative source paths resolve against the selected manifest.

The manifest schema below is implemented by the current CLI. The separate
[host profile document](../../docs/ideas/host-profiles.md) is a historical
proposal for a future schema and does not describe the current manifest.

```toml
[package]
name = "example"
version = "0.1.0" # optional package metadata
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
`Project::load` inventories the selected package without following dependencies.
`PackageGraph::load` resolves local source and binary paths, shares repeated
source package nodes, and rejects source cycles, duplicate package identities,
conflicting alias selections, missing exports, and exports that are not public
top-level functions or types. `PackageGraph::compilation` produces an
alias-qualified source module view, selected export mapping, package identities,
and package-local preludes for the resolver. Core Wasm builds can resolve and
bundle direct source package functions and types through that view. It also
exposes selected, validated binary export signatures to the linking stage.
Core Wasm library builds attach versioned `memobits.package.interface` metadata
for supported scalar, empty-tuple, owned String, recursive List, record, array,
enum, outcome, and borrowed String Option result signatures. The current package
interface format is v12, independently versioned from entry outcome metadata.
Wasmi and
Wasmtime copy supported owned values and nested String/List allocations across
independent module memories, then clean transferred inputs and results. The
exact public shapes and metadata compatibility rules are in the [package
dependency contract](../../docs/language/package-dependencies.md).
Binary graph loading validates metadata, package selections, and exact Wasm
function signatures, and rejects unlisted function exports. Selected binary
functions have resolver-visible external declarations; their calls lower to
package-qualified Wasm imports. Non-external binary dependencies are embedded
with their selected export sets and instantiated in dependency order by both
runtimes, including transitive bundled packages. Core builds store external
binary dependencies in a deterministic adjacent sidecar with SHA-256 hashes;
nested external dependencies are flattened into the same sidecar. Artifact
`run` and `exec` validate and load this graph before starting the guest.
Source and binary dependencies may be marked `external = true`; external
dependencies are carried in the adjacent hash-checked sidecar. Source package
builds are compiled into their own artifacts before being linked.

`src/math/vector.mb` maps to `math::vector`; `mod.mb` has no special meaning.
Candidates sort by module name. Paths are canonical absolute paths; symlink
entries inside the source tree are rejected to prevent loops and aliases.
Non-`.mb` files are ignored. Directories may contain non-module assets; only
paths leading to a `.mb` file must have identifier components.

The project layer inventories all source candidates; the resolver selects
reachable modules and checks references and visibility. Discovery includes
unreachable candidates, without implying that every candidate will be compiled.
Remote fetching and broader linking modes remain open. See the [package dependency
design](../../docs/language/package-dependencies.md) for the staged local linking
contract.
