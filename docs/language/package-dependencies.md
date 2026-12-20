# Local package dependencies

Use `mb build --lib --core` for an importable binary dependency.
`mb build --lib` produces a Component for a WIT consumer.
[Component package linking](component-model-contract.md#linking-local-packages)
covers direct scalars, owned transfers and startup permissions.

Memobits supports local source and binary dependencies with lock format v2.
Remote distribution is deferred. The linking contract is private to Memobits.

## Identity and references

A package is identified by the exact pair `(package.name, package.version)`;
an omitted version is the distinct unversioned identity. Names are not
case-folded or inferred from directory names. A dependency table key is a
local source alias and is the qualifier used by its importer. Two aliases may
refer to one identity only when they resolve to the same canonical local
manifest, select the same exports and agree on placement and resolved memory model.
Mixing placements for one source manifest is a project error. Internal
module paths cannot bypass the selected names. Two different manifests with the same
identity are an error.

`[dependencies.geometry]` exposes only the declarations selected by its
`import` list. An empty list means all target paths in the dependency's
`[exports]` table. Listed paths select public definition targets, not the local
aliases in the importing manifest. Every selected name must exist and resolve to a public function or
public type. Source packages may also export interfaces. In source, the dependency alias is the leading path segment:
`use geometry::Point;` imports the type. Call a selected source function
as `geometry::make_point()` or import it with `use geometry::make_point;`
and call `make_point()`. Use the exported name even if the declaration has
a different internal name. A module inside the dependency can have the same
name as the consumer's alias. Its paths remain relative to its own package.
Generated binary package declarations already carry fully qualified type
paths. The resolver preserves their package prefix exactly once.

Run `mb test` separately for each source package. The consumer's test
artifact contains its own tests only. A dependency's tests are excluded
before resolving their bodies in the consumer.

Package aliases activate only the explicitly imported package boundary.
Cross-package extension candidates follow the existing module rule: public
extensions are visible when their package alias is directly imported as a
module; symbol imports alone do not activate them. Candidate identity includes
the declaring package's exact identity and source module.

## Local dependency graph

Dependency `path` values are resolved relative to the containing manifest.
`type = "source"` points to a directory containing `project.toml` (or directly
to that manifest). `type = "binary"` points to a local Wasm artifact. Network
URLs and implicit registry lookup are rejected. Source dependencies are
recursively loaded; a cycle is rejected with the full alias path. Repeated
references to the same canonical package share one definition for each
function and type, including across a diamond of source dependencies.
A module import through either alias makes the same public extensions visible.

The first linker supports core Wasm modules only. It checks the complete
selected interface before producing output: function parameter and result
types, visibility, aliases, and package identity must agree. A mismatch fails
before guest invocation and preserves any existing output artifact.

Scalar parameters/results, empty-tuple parameters, owned `string`
parameters/results, recursive `List<T>` values with primitive or String leaves
through sixteen levels, nominal records/enums, fixed arrays, and Borrow/Share
parameters for supported scalar and aggregate types are supported. Empty tuples
cross the core Wasm boundary as the compiler's zero-sized-value sentinel and
cannot expose or retain memory owned by the caller. Package calls use private
memory, reserve, and release exports validated against the interface. The
runtime recursively copies UTF-8 bytes, List buffers, and canonical aggregate
values into callee-owned storage before the call. Owned arguments transfer
ownership and release the caller allocation; Borrow/Share arguments are copied
into temporary callee storage and cleaned after return while the caller retains
its value. Returned owned values are copied into caller-owned storage and callee
allocations and temporary descriptors are released. These rules apply to
source, bundled and external binary calls in both Wasmi and Wasmtime.

Package interface v8 represents the result shape `(borrow string)? from
parameter`; interface v9 adds nested Option chains ending in the same borrowed
String view. The result metadata records the source parameter and Option depth.
After the package call, the bridge reads each nested tag while the callee's
copied source is still alive, computes the returned view's byte offset, and
writes a caller-owned descriptor that points into the caller source. It then
releases the callee's result and temporary source. The caller's existing loan
analysis controls how long that view can be used. User-defined record results
support exactly one borrowed Option field. Interface v10 records the result
record identity, source parameter, Option depth and field-index path, including
the containing record's direct field index. The bridge copies owned sibling fields, rehomes
the borrowed view into caller source storage, then cleans the callee record and
temporary source. Interface v11 adds fixed arrays of borrowed Option chains,
recording the source parameter, Option depth and array length. Wasmi and
Wasmtime rehome each array element into its matching caller descriptor slot
before cleaning the callee copy. WIT supports the same shape as fixed-length
tuples with canonical `post-return` cleanup. Interface v12 adds one borrowed
Option payload path for a custom enum result. Wasmi and Wasmtime first copy the
enum and owned sibling payloads, then rehome the view only when that variant is
active, and finally clean the callee enum and temporary source. Untyped raw
Wasm conventions remain unsupported.

### Owned aggregate ABI requirements

Adding an aggregate tag to the metadata alone would not make that signature
safe. A core Wasm function type only records scalar machine types;
it does not record the source type, memory that owns a pointer, nested element
layout, or cleanup obligation. Passing the root module's String/List/record
pointer directly to a separately-instantiated dependency would make the
dependency dereference its own unrelated memory.

Borrow/share parameters do not pass caller pointers directly into a dependency.
Metadata records the parameter access and canonical value type, and lowers the
parameter as an i32 address in the package module. The host bridge validates the
source range, deep-copies owned aggregates into callee memory, and releases
only that temporary after the call. Scalar references copy their inline bytes.
Caller allocations remain caller-owned for both Borrow and Share.

Acceptance covers source, bundled core Wasm, and external binary sidecar calls
through Wasmi and Wasmtime. Integration cases include borrowed String, scalar,
fixed array, and record values plus a shared `List<String>`, and verify that the
caller can still use every value after the call. Package ABI tests verify
canonical aggregate layouts, active enum payload handling, allocator exports,
copy rollback, and cleanup. Isolated source dependencies are compiled bottom-up
as local package artifacts, and nested sidecars are flattened into the root
artifact set. Remote fetching remains outside this local dependency contract.

## Artifacts and composition

`external = false` (the default) bundles selected local dependencies into the
root core Wasm module. Function and type identity remains package-qualified;
dependency names are not rewritten to the root package identity. The compiler
also writes a [JSON locator](artifact-header.md). A self-contained module
can run without its locator.

For core Wasm builds, `external = true` keeps a binary dependency separate. The
build emits a deterministic dependency directory next to the root artifact,
with one artifact per exact package identity and a manifest listing aliases,
identities, paths, selected exports and SHA-256 hashes. Temporary outputs are
fully written and validated before any destination is replaced; a failed build
restores the previous artifact set. `mb run` resolves those paths
relative to the root artifact and reject missing or hash-mismatched dependencies
before starting the guest. Sidecars from binary dependencies are flattened into
the root artifact's sidecar. Move `name.wasm`, `name.json` and
`name.wasm.dependencies/` together, including its `manifest.json`. Source dependencies with `external = true` remain
supported for core Wasm builds: they are compiled bottom-up as versioned package
artifacts, then their nested external dependency closure is flattened into the
root sidecar manifest.

Source packages inherit the root allocation policy. An explicit
`allocator` conflict or a different explicit `fixed_heap_pages` under a
root with an explicit page count is PE006. Internal source shares its
enclosing module's pool. With `allocator = "fixed"` and an automatically
sized root, each isolated source module has independent memory and
can pin its own page count. A request for 20,000 `u32` elements fits an automatically
sized pool but exhausts a single heap page in that separate module.
See the [fixed memory tests](../../crates/memobits-cli/tests/fixed_memory_packages.rs).

Binary artifacts must contain the private `memobits.package.interface` custom
section produced by Memobits. It records package identity and exact exported
signatures. Artifacts without this section, with duplicate exports, or with an
interface that differs from the selecting manifest are rejected. The section
is versioned independently from the experimental entry ABI. This check is a
compatibility guard for local Memobits artifacts, not a stable ABI guarantee.

## Determinism and failure behavior

Graph traversal, export selection, symbol assignment and dependency manifests
are sorted by alias and canonical identity. Equivalent builds produce the same
bytes. Dependency cycles, duplicate identities, unresolved selected exports,
private exports, unsupported signatures, missing files, hash mismatches and
interface mismatches are source- or manifest-located errors. No guest is
started after any such error, and the root artifact is not partially replaced.

## Local lock file and reproducible dependency graph

The distribution slice uses a root-level `memobits.lock` with format
version `2`. Package versions remain exact identity strings; local dependency
manifests select one package and do not introduce version ranges or a
registry. An omitted version remains distinct from every named version.

The lock records the root identity and every dependency edge in the transitive
graph, sorted by parent identity and alias. Each edge records its source kind,
the manifest-relative source path, target identity, selected export paths, and
the resolved memory model and whether that edge is bundled or external. Each source package node records a
SHA-256 digest over its exact `project.toml` bytes and the exact bytes of every
module listed by the loaded project. Each binary node records the digest of
the exact Wasm artifact bytes and its validated package interface identity.
Paths are stored relative to the owning manifest so a workspace can be moved
without changing the lock. The lock does not hash generated `target/` output;
build artifacts are outputs, not package inputs.

`mb lock` writes or refreshes the lock atomically. `mb lock --check` verifies
the current graph without writing. When a lock exists, build, check, run and
test validate it and fail on a stale graph instead of silently changing it.
`--locked` requires a lock to exist and is available on those commands for
CI or release builds. Updating a package, its selected exports, edge mode or
source files requires an explicit `mb lock` run. A mismatch is diagnosed
before compilation or guest execution, and a failed refresh preserves the
previous lock.

Transitive policy is edge-local: `external = false` bundles that dependency
into its parent artifact; `external = true` places the dependency in that
parent's sidecar closure. The lock captures each choice at every edge.
An identical root bundle can satisfy a child's external reference.
The package identity and digest must both match. The
existing sidecar manifest continues to hash the produced artifact bytes, while
the project lock hashes package inputs. Remote fetching, registries, semantic
version ranges and publisher signatures remain later distribution work.

## Acceptance sequence

1. Load source package graphs, validate identities and cycles, resolve local
   paths, and verify that every selected (or default-selected) export points to
   an existing public top-level function, type or interface. For example,
   the [package test](../../crates/memobits-cli/tests/alloc_layer.rs) implements a source
   dependency's `KeyIdentity` interface on a type declared by the caller.
   This support does not extend the binary package format.
2. Direct and transitive source modules are now exposed under dependency alias
   namespaces. Selected public source imports resolve through their
   manifest export aliases, and lowered functions/types retain the declaring
   package identity. Loaded source module signatures are checked. Public
   extensions follow direct package-module imports; symbol imports alone do
   not activate them.
3. Compile internal source dependencies into their importing module. Repeated builds are
   byte-identical in integration tests, and dependency failures preserve prior
   output. Isolated source dependencies compile to local package
   artifacts before the importer is resolved.
4. Core library builds emit versioned binary interface metadata for supported
   scalar signatures, empty-tuple parameters, owned String parameters/results,
   Borrow/Share parameters for supported scalar and aggregate types, recursive
   `List<T>` signatures through sixteen List levels, and nominal
   record, enum, and fixed-array signatures. Only interface v12 is accepted.
   It records array, list and string shapes, canonical enum tags and payload
   layouts, record fields, offsets, sizes, alignment, type aliases and
   recursive type references. Enum signatures cover
   owned unit, primitive, String, List, record, and enum payloads; only the
   active variant payload is copied and cleaned. Fixed arrays with supported
   element types preserve canonical strides and recursively copy owned values.
   Wasmi and Wasmtime recursively copy and clean records, enums, arrays, Lists,
   and nested String allocations; Borrow/Share inputs are copied and cleaned
   without transferring caller ownership. Graph loading validates package identity, selected
   targets, exact Wasm function signatures, and rejects unlisted function
   exports. Selected binary functions and types now appear as resolver-visible
   external declarations; source calls type-check and lower to imports named by
   exact package identity. `external = false` binary artifacts are embedded
   with selected export sets. Wasmi and Wasmtime instantiate the binary package
   graph in dependency order, including nested bundled packages. Direct and
   transitive binary import execution is covered in source and standalone
   artifact tests.
5. Core binary dependencies support owned records and enums with primitive,
   String, List, record, and enum payloads, plus fixed arrays with supported
   owned elements, across source, bundled, and external sidecar calls. Binary
   dependencies support `external = true` sidecars, manifest
   validation, SHA-256 checks before execution, recursive closure flattening,
   and rollback-aware replacement of the Wasm/sidecar artifact set. Isolated
   source dependencies are compiled bottom-up and their transitive sidecars are
   flattened into the selected root artifact.

## Dependency memory

Each edge selects its own model. To combine a local helper and an isolated
codec in one artifact, use the following declarations.

```toml
[dependencies.helper]
type = "source"
path = "../helper"
import = []
memory = "internal"

[dependencies.codec]
type = "source"
path = "../codec"
import = ["api::echo"]
memory = "isolated"
```

| Declaration | Default or `auto` | Explicit choices |
| --- | --- | --- |
| Bundled source | internal | internal, isolated |
| External source | isolated | isolated |
| Binary | isolated | isolated |

Internal source compiles into the importing module. Isolated source is
precompiled against the binary package ABI. Each separate instance owns
its linear memory. Isolation does not change host permission checks or
the allocator policy. `external` controls file placement in Core builds.
Component builds embed package instances. The [Component contract](component-model-contract.md#linking-local-packages)
lists the supported transfers. Unsupported combinations fail without
switching models. Consult `dependency_memory` in the output JSON for
direct aliases and `memobits.lock` for the complete source graph.
