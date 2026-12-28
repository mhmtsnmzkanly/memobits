# Choosing a host

Run commands from the repository root. Use the default native installation
for both engines. The [guide](../../examples/guide/README.md) supplies the
source, Core and Component build commands. The [platform suite](../../crates/memobits-runner/platform/README.md)
supplies the debug binaries, Playwright and Chromium setup. Set
`runner=crates/memobits-runner` for the commands below.

`--core` selects a standalone module. It can still require host imports.
`--host core` selects an import-free target. Neither option confers permission.
Source and Core default to Wasmi, with explicit Wasmtime available on a
default installation. Component execution requires Wasmtime. A light build
can emit Components but cannot run them. A failed run never retries with
another engine.

| Artifact and entry | Provider and authority | Default memory and time boundary | Refusal and cleanup | Command and fixture |
| --- | --- | --- | --- | --- |
| Source or Core, main | CLI, declared imports and CLI permissions | Module memory declaration, CLI fuel per run | Unsupported imports fail, drop instance | `mb run --project examples/guide/project.toml` and [standalone guide](../../examples/guide/README.md) |
| Component, lifted entry | Wasmtime, CLI permissions | Component memories, CLI fuel | Missing engine or unsupported imports fail, drop instance | [Guide Component build and run](../../examples/guide/README.md) |
| Event Core, main per event | Native Wasmi or Wasmtime, operator JSON outside site | 256 pages, fuel resets per turn, policy idle limit | Dispatch denial kind 3 status 1, shutdown releases resources | `python3 "$runner/platform/verify.py"` with [inventory](../../crates/memobits-runner/platform/inventory/src/main.mb) |
| Event Core, main per event | Page broker, browser policy and browser permissions, Worker by default | 256 pages, Worker deadline 2 s per turn, trusted page calls cannot be interrupted | Dispatch denial kind 3 status 1, close session or abort | `python3 "$runner/platform/verify.py"` with [dashboard](../../crates/memobits-runner/platform/dashboard/policy.json) |
| One-shot Core, descriptor entry | [Isolated Worker](../../crates/memobits-runner/web/isolated.mjs), explicit allow list, no custom callbacks | 256 pages, 2 s including startup | Rejected promise, terminate on completion or failure | `node "$runner/web/isolated-test.cjs"` with [test fixtures](../../crates/memobits-runner/web/isolated-test.cjs) |
| Trusted Core library, exported methods | [State session](../../crates/memobits-runner/web/state-session.md), trusted embedding selects exports | Module memory, synchronous calls have no fuel or deadline | Invalid operations fail, dispose owned state and close | [Station build and test](../../crates/memobits-runner/web/state-session.md) |

A Wasm page is 64 KiB. These limits exclude host allocations. Closing a
session cannot undo completed writes. The interactive Worker has a message
bridge to the page and shares its origin. The isolated Worker has no such
application provider. Neither native inventory nor ordinary CLI execution
provides a DOM. Browser hardware grants still depend on actual device and
browser support.
