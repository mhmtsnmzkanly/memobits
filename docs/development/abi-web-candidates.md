# Evaluating ABI and Web support for 1.x

This is a proposed scope for an owner decision. Memobits remains pre-1.0.
Use the [current contract](../compatibility.md) when upgrading. No wire
version, release designation or supported operating system changes here.

## Which promises would be useful?

A developer should be able to update a runner without rebuilding an
unchanged, supported application. A Web author should be able to update
the browser SDK without rewriting working UI and storage calls. These
require separate evidence. [Semantic Versioning](https://semver.org/spec/v2.0.0.html)
requires a declared public API. Define it by observable operations, target
and supported reader direction, with fixtures independent of the writer.

| Proposed first commitment | Behavior to retain | Boundary left in preview |
| --- | --- | --- |
| Core applications on both tool profiles | Read header and locator v2, match exact bytes, negotiate declared grants before execution, call a zero-argument entry and decode the documented scalar results and optional i32 entry v12. Reject unsupported formats. | Arbitrary Wasm, raw heap offsets exposed to clients, all other entry shapes until sampled independently |
| Core packages | Preserve already built internal, isolated, bundled and external codec examples with their dependency identities. Verify lock v2 when rebuilding from source. Test copying an owned byte list with package v12. | General binary compatibility for every record layout, foreign allocators, cross-instance loans and retained sessions |
| Components on the default profile | Execute a saved application with the declared WIT and supported result. Check exact host imports at `memobits:host@1.0.0`. Retain the documented refusal on light installations. | Unlisted WIT worlds, unbounded nesting and broad host interoperability |
| Web source and package | Support the manifest-free layout, explicit policy, build and preview commands, SDK resolution, pure tests and distribution as one complete site. | SDK internal filenames as a public API, arbitrary mixing of files, service worker upgrades across incompatible site versions |
| Web execution on a named Chromium version | Check the trusted descriptor against the guest. Keep the documented scalar wire signatures, turn order and refusal semantics for a specific set of UI, state, network and IndexedDB operations. Support a dedicated Worker with cancellation and limits. Restrict direct page calls to trusted, terminating code. | Unbounded synchronous calls on the page, all browsers, timing guarantees, hardware access, GPU, media and all untested events |

The first two rows deliberately separate entry decoding from linking a
package. An application result of 42 exercises neither all owned payloads
nor every cleanup path. The [v12 fixtures](../../crates/memobits-package-abi/README.md)
include independent literal bytes, prefix truncations, adjacent version
refusals and mock allocation cleanup. The [executable rehearsal](../../benchmarks/development/verify/README.md)
adds actual writer and reader pairs, source removal, damaged locators,
external dependency mismatch and archived rollback. The codec exercises
text and a public record. A [separate owned byte fixture](../../benchmarks/development/verify/README.md#owned-byte-lists-across-package-versions)
passes lists directly across isolated Core memories. The record containing
a list still has only the literal fixture and mock release here. A mock allocator
cannot certify a native or guest allocator. Keep fixed-memory and
failure-path tests alongside it.

## What must remain observable?

- [WIT](https://component-model.bytecodealliance.org/design/wit.html)
  describes interfaces and worlds. Specify behavior separately. The
  [Canonical ABI](https://github.com/WebAssembly/component-model/blob/main/design/mvp/CanonicalABI.md)
  defines lifting, lowering and optional post-return. For each supported
  [Component adapter](../language/component-model-contract.md), test
  decoded values and resource release. Never pass a private Core entry
  cell directly to a WIT consumer.
- A trusted descriptor binds a digest to a specific module. Ship policy,
  modules and descriptor together. Anyone able to replace both bytes
  and descriptor can produce a matching pair. Grant checks, origin
  restrictions and validation are still required. With no network grant
  the Inventory request must never reach the server. With no storage grant
  its earlier permitted fetch may have completed. No database may appear.
- [Memory growth](https://developer.mozilla.org/en-US/docs/WebAssembly/Reference/JavaScript_interface/Memory/grow)
  can detach old views of non-shared Wasm memory even for zero growth.
  Reacquire the current buffer and validate ranges before copying. Retain
  an owned snapshot across asynchronous turns. Keep guest references
  within one live instance.
- [Worker termination](https://developer.mozilla.org/en-US/docs/Web/API/Worker/terminate)
  can interrupt work immediately. The broker owns shutdown, drops late
  events, cancels outstanding work and disposes handles independently of
  guest cleanup. A timeout cannot undo a previously committed write.
  Do not promise interruption of a synchronous guest running on the page.
  See the [session](../../crates/memobits-runner/web/platform/session.mjs)
  and [transport](../../crates/memobits-runner/web/platform/transport.mjs).

## Upgrade, rollback and promotion gates

1. Retain a complete prior tool pair and SDK per target and profile,
   their hashes, the frozen previous guide, source graph, lock, artifacts,
   locators, dependencies, expected outputs and an application data backup.
   Run the [two-direction rehearsal](../../benchmarks/development/verify/README.md#compatibility-rehearsal).
   Split tests for an older runner reading newly produced features from
   tests for a new runner reading existing artifacts. An old reader may
   reject a newly introduced format. It must do so before executing it.
2. Run the [Web matrix](../../benchmarks/development/verify/README.md#inventory-web-upgrade-rehearsal)
   for both writers and both host implementations. Include fresh contexts,
   page and Worker, descriptor mutations, denied effects and session
   cleanup. Compare hashes before interpreting a repeated SDK as an upgrade.
   Test persistent data separately, including a failed write and retry in
   [Dispatch Desk](../../benchmarks/development/dispatch-desk/README.md).
3. Restore the entire known-good installation and the previous site as a
   unit on failure. Restoring application code does not roll back IndexedDB.
   Require an application-specific data migration or a compatible snapshot
   before changing a persisted schema. Never patch a version field to make
   an incompatible artifact load.
4. Before promotion, freeze a public baseline for each row. Independently
   exercise every promised adapter and negative case on the declared OS
   and browser versions. Require a conformance run for an actual older
   release and an independent human install, upgrade and recovery. For
   Web, document a supported browser window and a way to identify compatible
   SDK and event revisions. Preserve an explicit rejection path for unknown
   revisions. Review breaking changes, license, support duration, reporting
   route and release signing with the owner.

The [beta checklist](beta.md) remains the decision record. Candidate tests
are local evidence only. Until these gates hold, pin the matching toolchain
and SDK and rebuild unsupported dependency graphs from source.
