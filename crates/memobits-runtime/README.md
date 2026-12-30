# memobits-runtime

`run(bytes, export)` validates a Wasm binary, rejects modules that require
imports, instantiates it, and calls a zero-parameter function export. The
scalar result is `Unit`, `I32`, `I64`, `F32`, or `F64`, matching the Wasm
representation. Standalone scalar results carry no source-level signedness
or narrow integer type.

For a batch of independent calls such as `mb test`, use
`PreparedCore::new(bytes, &options)`, inspect `exported_functions()` and call
`run_with_host` on the mutable preparation. Discovery validates every
function. The first call consumes the discovery module. Later calls parse
the same immutable binary with the same configuration and reuse that
validation. The private Wasmi reparse path accepts no replacement bytes
or configuration. Text input never uses the binary shortcut.

Each call has a fresh engine, module, store, instance and fuel allowance.
Wasmi charges lazy function translation to the executing store. Sharing
translated code could change which tests exhaust fuel. Bundled dependencies
and host grants are checked per invocation. Guest isolation does not undo
external effects of a permitted host call.

For isolated Core packages, both engines use the private
[transfer helper](src/transfer.rs). The adapters retain memory access,
allocation, invocation and view translation. See the [release order and
allocator failure policy](../../docs/compiler/refactor/README.md#package-transfers) before changing
ownership or error handling in either adapter.

For authorized imports, `run_with_capabilities` and the Wasmtime adapter
check the module, slot types and [provider signatures](../memobits-host/src/console.rs).
They link callbacks to the native provider and supply guest memory for
the duration of each call. Each run owns its pending line. The public
`HostCapability` and `CONSOLE_EOF_SCALAR` exports remain available here.

For `main` with a `memobits.entry` custom section, the runner validates the
private adapter and decodes its return cell as `RunValue::Option` (`Some` or
`None`), `RunValue::NestedOption` (the recursively nested `Some`/`None` state
through the supported depth), or `RunValue::Outcome(EntryOutcome)` (`Ok`,
`OkSome`, `OkNone` or `Err`).
Success payloads retain their Memobits primitive types. `Err`
carries the qualified concrete error name (or `Error` for the root) and its
`u32` code. Malformed adapter metadata, signatures, or return cells report
`RunError::EntryAbi`. See the [outcome ABI notes](../../docs/compiler/architecture.md#runtime-engines-and-entry-adapters).

`run_with(bytes, export, &RunOptions { fuel })` takes the same inputs with an
explicit budget. `RunOptions::fuel` is `Some(n)` for `n` fuel units of metered
execution, or `None` for unlimited execution, which does not enable fuel
metering at all. `run` uses `RunOptions::default()`, which is metered with
`DEFAULT_FUEL` (ten billion units). The `mb` CLI exposes this as `--fuel N` and
`--no-fuel-limit`.

Errors distinguish invalid modules, unsupported imports, instantiation failures,
missing exports, unsupported signatures, traps, fuel exhaustion, and stack
overflow. A recognized checked failure with a valid `memobits.traps` table
returns `RunError::Checked` with a `TrapReason` and an optional source
location. The engine adapters validate the full UTF-8 payload and header,
then decode only the requested one-based record. Unreadable records still
occupy a slot. Missing or blank slots keep the reason without a location.
Missing tables, invalid headers and invalid UTF-8 keep the generic trap.

Lookup time scales with payload size. Only the selected file name and
line text need owned storage, and either can still be large. Debug-file
validation retains full-table decoding. This API provides no general
sandbox guarantee.

Run tests with `cargo test --offline -p memobits-runtime`.

## Transfer regression coverage

[Core rollback probes](../memobits-cli/tests/package_rollback.rs) record guest
entry and release order under Wasmi and, when enabled, Wasmtime. A valid
owned result containing invalid UTF-8 must release its bytes and descriptor
before reporting failure. Invalid allocation metadata instead prevents a
release through that pointer. Bounds and capacity checks cannot prove
allocator provenance. A trapping destructor can prevent complete cleanup.
Discard the trapping instance. The Component probe separately checks that
a Wasmtime post-return trap suppresses a successful scalar result.

[ABI tests](../memobits-package-abi/src/tests.rs) cover reserved ranges,
invalid discriminants, signature mismatches and borrowed views outside the
declared source. [Package tests](../memobits-cli/tests/fixed_memory_packages.rs)
compare one aliased string call across internal and isolated source, bundled
and external Core dependencies under both allocator policies. Each valid
guest repeats the call within one instance. The same source must reject
a second move. The [memory cap tests](../memobits-cli/tests/fw07_memory_stability.rs)
exercise repeated owner transitions with bounded memory.

[Project tests](../memobits-cli/tests/cli_cases/project.rs) exercise lock drift,
cycles, package lists and nested borrowed options.
[Host selection](../memobits-cli/tests/host_selection.rs) and
[standalone loading](../memobits-runner/tests/standalone.rs) cover transitive
policy and locator mismatches. [Component tests](../memobits-cli/tests/cli_cases/components.rs)
decode WIT and exercise deep owned lists and options. Exporting a copied
option to a Component differs from importing a cross-memory reference,
which the package tests reject. These suites exercise selected supported
shapes at each boundary. They do not imply every combination is supported.
