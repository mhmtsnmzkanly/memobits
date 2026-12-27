# Host and wire boundary audit

For current browser allocation and transfer behavior see [Phase 6](phase-6.md).

This audit records the Phase 0 baseline at `fb71d178`. See [Phase 3](phase-3.md) for the implemented native changes and measurements.

## Baseline architecture

The portable artifact remains a standalone CLI application with custom imports. The native platform rejects other header shapes and verifies the artifact before constructing its registry ([native entry](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-runner/src/platform/mod.rs#L402-L441)). Browser transport separately checks Wasm import signatures and rejects start sections ([inspection](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-runner/web/platform/transport.mjs#L25-L120)). The typed Web facade wraps integer identifiers and maps status and event codes ([Web API](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-runner/web/platform/web.mb#L6-L50)). Those wrappers do not confer authority.

The scalar ABI stages commands with begin, push or forward, and finish. Each push carries up to three bytes. Forward copies a range from the current event into a pending command. Native validation checks range, mode, UTF-8 and a 1 MiB turn budget and 128 command limit ([wire](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-runner/src/platform/mod.rs#L45-L157)). The browser grows a temporary buffer geometrically and slices it on finish ([transport](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-runner/web/platform/transport.mjs#L167-L245)). The native registry locks the wire on each call. Begin, push, forward and indexed reads construct an integer argument vector. Finish and no-argument reads such as `wire_len` skip that conversion. The [runtime bridge](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-runtime/src/custom.rs#L61) already stages argument values on the stack ([registration](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-runner/src/platform/mod.rs#L158-L204)). Neither path exposes guest pointers or transfers ownership of linear memory.

## Turns and ownership

A synchronous call stages commands and returns. Native dispatch takes the command vector, processes commands and fairly polls timers, channel events and sockets. Its idle loop waits up to 10 ms between polls ([dispatch](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-runner/src/platform/mod.rs#L443-L520)). This can affect socket latency independently of wire speed. Browser sessions queue events, schedule with setTimeout, validate batches and dispatch to the page broker ([session](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-runner/web/platform/session.mjs#L44-L105), [pump](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-runner/web/platform/session.mjs#L136-L151)). Worker instances persist between turns; init transfers a copied module buffer ([worker](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-runner/web/platform/worker.mjs#L1-L23), [session init](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-runner/web/platform/session.mjs#L160-L176)). Page calls cannot be preempted by a JavaScript timer. Worker termination can interrupt a stuck guest.

The page owns DOM and graphics handles. Broker grants and handle limits are checked at use, and subtree disposal removes listeners and elements ([broker](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-runner/web/platform/broker.mjs#L18-L62)). Graphics obtains 2D and WebGL2 contexts and deletes GPU objects on disposal ([graphics](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-runner/web/platform/graphics.mjs#L246-L246), [cleanup](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-runner/web/platform/graphics.mjs#L858-L870)). Services scope endpoint IDs, origins, storage namespaces and keys, and use IndexedDB transactions and fetch ([services](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-runner/web/platform/services.mjs#L29-L54), [transactions](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-runner/web/platform/services.mjs#L122-L180), [cleanup](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-runner/web/platform/services.mjs#L710-L734)). Native storage uses explicitly configured SQLite with page quota ([storage](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-runner/src/platform/store.rs#L16-L95)). Browser storage is subject to browser quota and eviction.

## Costs and limits

For N bytes sent with pushes, the minimum is ceil(N/3) push imports plus begin and finish. Forward uses one import for the range plus begin and finish. The [whole-event wrapper](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-runner/web/platform/wire.mb#L35-L39) also reads the mode and length. Both copy N bytes into the command buffer. Browser finish copies N again; growth can copy additional capacity. These are modeled counts from code, not instrumented allocation measurements. Browser enqueue copies binary payloads, and Worker messages use structured clone for events and batches without transfer lists ([queue](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-runner/web/platform/session.mjs#L80-L91), [worker](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-runner/web/platform/worker.mjs#L10-L18)). Browser implementation details can introduce additional copies. Native forward extends a Vec and can reallocate.

## Risks and gates

Keep the existing scalar ABI and artifact behavior until compatibility tests establish an alternative. A future bulk-memory ABI would need bounds checks after memory growth, explicit lifetime and version negotiation. It would not make fetch or IndexedDB synchronous. An ordinary Wasm import returns synchronously under the [JavaScript API](https://webassembly.github.io/spec/js-api/). The [Fetch standard](https://fetch.spec.whatwg.org/) and [IndexedDB standard](https://www.w3.org/TR/IndexedDB-3/) define asynchronous operations. A promise is not an i32 completion. Retain request IDs and completion events; test out-of-order completion, close during pending work and denial before side effects.

Origin allowlists constrain destinations while CORS controls response access. A permitted request can reach a server before a CORS rejection. Same-origin scripts can access the same IndexedDB database directly. A namespace is an application policy boundary, not an origin security boundary. The isolated Worker import allowlist and limits are separate from trusted persistent sessions. Keep both acceptance suites, including malformed imports, exhausted budgets, cancellation and resource cleanup. Browser hardware and permissions require separate real-device coverage.

## Measurement procedure

Run `python3 docs/compiler/refactor/host-measure.py` from the repository root after building the release CLI, runtime and web_descriptor example. Set `MEMOBITS_MB` and `MEMOBITS_RUNTIME` to override the native executable paths. Set `MEMOBITS_DESCRIPTOR` to override the descriptor path. This builds the existing inventory guest, serves loopback only, checks result 42 for both native engines and measures 30 sessions after five warmups. Browser page and Worker measurements include startup, timer, fetch and IndexedDB. Native timings include process startup, verification, compilation, timer, HTTP and SQLite. These are end-to-end costs and cannot isolate the wire or engine. Use Linux with glibc memusage, the release native binaries, fixture builder tools and Playwright Chromium. Node must resolve the playwright package via local dependencies or NODE_PATH. The fixture uses a 10 ms timer, so it is unsuitable for estimating per-import cost.

The CSV run additionally measures a 1,120,000-byte stream with one `wire_byte` import per byte and a `wire_len` check per loop iteration ([guest](https://github.com/mhmtsnmzkanly/memobits/blob/fb71d178aae27cb99a86d72d9e15fe4d2a572e2a/crates/memobits-runner/platform/csv/src/main.mb#L15-L33)). Its reported throughput includes parsing, HTTP, event dispatch and process startup. The import count is a source-level estimate. A dedicated host-call microbenchmark remains necessary to separate registry and guest execution costs.

## Measured results

The release CLI and runtime were built with the default features, using
Wasmi 2.0.0 and Wasmtime 38.0.4 from Cargo.lock. Chromium reported
161.0.8219.4 via Playwright. The loader reads the standalone artifact,
checks its header and import restrictions and verifies it before running
turns. The browser loader checks the descriptor digest and ABI. The benchmark
also checks SHA-256 against the descriptor before executing each fixture.

Inventory used five warmups and 30 timed sessions. All returned 42.

| Host | p50 ms | p95 ms |
| --- | ---: | ---: |
| Native Wasmi | 14.71 | 15.16 |
| Native Wasmtime | 20.13 | 21.47 |
| Chromium page | 14.80 | 16.90 |
| Chromium Worker | 28.90 | 34.70 |

CSV used three warmups and ten timed processes per engine. All returned
160000. The following medians average the two middle observations.

| Engine | Median ms | Min–max ms | Approximate MiB/s |
| --- | ---: | ---: | ---: |
| Wasmi | 518.10 | 510.09–526.79 | 2.06 |
| Wasmtime | 134.46 | 129.37–144.34 | 7.94 |

The CSV guest reads each of the 1,120,000 bytes once with `wire_byte` and
checks `wire_len` on each iteration, with additional checks at chunk ends.
This gives a source-level lower bound of 2,240,000 imports, excluding
metadata and command imports. These are end-to-end transfer and parsing
rates. They do not establish the cost of an isolated import. Time samples excluded allocation profiling. Results include
localhost server and OS scheduling effects and are a single-machine sample.

Inventory p50 and p95 use the 15th and 29th sorted observations of 30.
Browser timing starts after prefetch and ends at the final result before close. Native
timing includes process launch and exit. These are different lifecycle
boundaries, so the table does not compare engine execution in isolation.

The [raw measurements](host-samples.jsonl) include SHA-256 for each guest.
The same inventory bytes ran in all four modes. CSV throughput was measured
on native only. From the fourth result callback (read command dispatched)
to the fifth (read result processed), the four-byte IndexedDB path took
0.30 / 0.50 ms on the page and 0.30 / 0.70 ms in Worker mode (p50 / p95).
This interval includes storage and scheduling. Small differences near
timer resolution need repetition.

### Native allocation pressure

One separate glibc memusage run per input counted malloc, calloc and
realloc calls for the complete process. Both payloads used the same
guest and record pair, with the stop result set to the expected row count.
The server and timing harness are separate processes.

| Engine | 14 B requests | 1,120,000 B requests | Large-run peak heap B |
| --- | ---: | ---: | ---: |
| Wasmi | 737 | 3,361,025 | 1,492,674 |
| Wasmtime | 8,306 | 1,128,433 | 1,716,381 |

The small-to-large difference includes engine, streaming and scheduling
work. It does not identify an allocator call site. Compare hoisting the
length read and using the existing three-byte word import, then separately
test checked fixed-arity argument matching. Preserve short tails and
signed sentinel values. Profile before adopting either. At a 64 KiB chunk
size a binary queue snapshot copies 65,536 payload bytes in page code.
A Worker send additionally requests structured cloning of that payload.
This is a logical byte model, not a count of browser-internal memory moves.

## Suggested gates

1. Preserve artifact and import compatibility and both native engine checks
   before changing transport. Verify rejected imports and malformed payloads.
2. Measure an isolated registry-call and bulk-copy fixture before selecting
   a new ABI. The CSV result shows a substantial host-dependent difference,
   but cannot attribute it solely to import dispatch.
3. Exercise pending fetch and storage cancellation, repeated close, stale
   handles and graphics disposal in Chromium. Test page and Worker modes
   separately. Maintain an isolated Worker suite for its narrower contract.
4. Evaluate resource quotas with instrumentation before changing defaults.
   The source-level copy model excludes browser internals and allocator growth.
