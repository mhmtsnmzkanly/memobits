# Building and checking portable applications

The application work starts at `db64990f`. That revision fixed the checkout
SDK layout observed on Cargo 1.101. The [prerequisite CI run](https://github.com/mhmtsnmzkanly/memobits/actions/runs/52464030067)
passed before this work began. Compatibility remains governed by the
[project policy](../../compatibility.md). No stable ABI, server deployment
or persistent storage guarantee follows from running these tests.

Start with the [source package quickstarts](../../../examples/libraries/README.md).
The [application index](../../../examples/README.md#host-examples) links to controls,
protocol examples, host grants and expected behavior. Use a fresh output
directory and matching compiler, runtime and SDK. The libraries, staging
adapters, application source and assets are distributed as repository
source. They are separate from the compiler tool archive.

The [acceptance report](verification.md) covers commands, independent
reviews, clean consumer trials and limits. The [public API check](../../../benchmarks/maturity/public-docs.md)
compares the [two libraries and staged adapters](../../../benchmarks/maturity/public-api.md)
with the checked-in source.

## Evidence by boundary

| Question | Decision and verification |
| --- | --- |
| Which methods own or borrow data? | [Generated registry and package inventory](core-api.md), [compiler operations](core-builtins.md), [collection contracts](../../../crates/memobits-core/collections.md) and [text allocation](text.md). Entries identify family evidence and limits on coverage. |
| When is a different data structure worth it? | [Two heap policies and 60 workloads](collections.md). Keep the compact FIFO and linear defaults. Select a bounded ring or an explicit key policy when the measured storage and ordering trade-off is appropriate. |
| Where can a module run? | [Host and ABI matrix](host-matrix.md). One immutable Core file can cross matching hosts. Component tests build a separate binary. Service imports require matching rights. |
| Which compiler decisions changed? | [Pipeline and diagnostics](compiler.md), [artifact comparisons](codegen.md). Verify selected generic methods, layout predicates, optimizer outputs and real calls separately. |
| What did the applications expose? | [Findings, fixes and regressions](issues.md). The adapters carry bytes, schedule host work and manage resources. Guest programs own application decisions. |

## Application matrix

| Consumer | Guest responsibilities | Boundary and failure checks |
| --- | --- | --- |
| [Fieldnotes](../../../examples/services/catalog/README.md) | HTML escaping, filters, validation, routing and edit flow | Native listener and SQLite. Verify form edits, invalid requests, rollback, restart and denied access in [loopback tests](../../../examples/services/catalog/test.py). |
| [Stock](../../../examples/services/stock-service/README.md) | JSON input, filters, order decisions and binary export | Bound SQL parameters, guarded writes and conflicts. [Exercise](../../../examples/services/stock-service/verify.py) concurrent submissions, limits, rollback, reopening and shutdown. |
| [Relay](../../../examples/services/board/README.md) | Task transitions, rendering, snapshots and stream scheduling | [Two browser clients](../../../examples/services/board/browser.cjs), disconnect, reconnect and persistence over bounded SSE. |
| [Streaming import](../../../examples/data/import-stream/README.md) | Chunked numeric CSV, JSON validation, record recovery and a non-cryptographic byte fingerprint | Console for stdin, optional loopback summary. [Cross-check](../../../examples/data/import-stream/verify.py) the pure parser with embedded input in a browser page and Worker. |
| [Marigold Market](../../../examples/games/mini-market/README.md) | Stock, movement, placement, sales and progression | Canvas atlas, ordering, [keyboard victory and state restore](../../../examples/games/mini-market/tests/browser.cjs). |
| [Sunpear Orchard](../../../examples/games/garden/README.md) | Collectibles, elevation, timing, movement and collision | Indexed WebGL meshes and texture, [interactive jump, victory and restart](../../../examples/games/garden/tests/browser.cjs). |
| [Cedarstead](../../../examples/games/colony/README.md) | Seeded resource crews, routing, building and map expansion | [12, 36 and 72 crews](../../../examples/games/colony/tests/browser.cjs), [twelve-cottage replay](../../../examples/games/colony/tests/victory.cjs) and a bounded visible set. |
| [Playhouse test range](../../../examples/games/game-lab/README.md) | Scene control, actions, animation and serialization | [Renderer](../../../examples/libraries/mb-game/tests/render.mjs) and [browser](../../../examples/libraries/mb-game/tests/browser.cjs) tests include resize, context loss, input, session and storage failures. |

## Reproducing the measurements

- [Native services](../../../benchmarks/maturity/services.md) report GET
  latencies, request rate, response size, process CPU and high-water RSS.
  Graceful shutdown is checked separately. Concurrent clients share a
  listener. No sustained external network load or production TLS is tested.
- [Typed Worker transfers](../../../crates/memobits-runner/web/state-session.md)
  compare logical payload sizes and browser time. A projection owns a copy.
  Do not keep a reference to guest linear memory across asynchronous work.
- [Game checks](../../../examples/libraries/mb-game/tests/README.md) report each replay's
  SHA-256 and results from Wasmi, Wasmtime, page and Worker. Distinguish
  animation frame intervals, Worker turn time, sampled JS heap, live handles
  and cumulative transferred bytes. The state library and the executable
  replay are separate build products sharing the same guest rules.
- [Cross-version runner](../../../benchmarks/development/verify/README.md)
  uses the previous compiler with its own guide and SDK. Both new-reader
  and old-reader directions matter. Keep game save versions independent
  of binary metadata versions. See [the verification contract](../../compiler/verification.md)
  for the wider compiler gates.

The local application runs use Linux x86-64, loopback sockets, disposable
SQLite databases and automated Chromium. Hardware GPU behavior, physical
touch devices, public network operation and human usability trials require
separate evidence. Browser permissions, persistence and rendering support
depend on the host. A trusted state library must be chosen by the host.

### Transfer and service observations

With the `97c63bca` Linux package, the [record benchmark](../../../benchmarks/maturity/transport.mjs)
sent the [same fixture](../../../benchmarks/maturity/transport.json) through
each adapter on Chromium 161.0.8219.4. At 16,384 rows, a Worker whole-list
query returned 65,540 payload bytes. Both 16-word projections returned 64
bytes. Worker median / p95 elapsed times were 0.3 / 0.4 ms for the whole
query, 0.1 / 0.2 ms for queryInto and 0.2 / 0.3 ms for fillInto. Opening a
fresh Worker and restoring a snapshot moved 131,080 bytes in both directions
combined and took 8.2 / 10.7 ms. Use the small projection for display and
reserve full state transfer for save or recovery. These counts exclude
browser internals, compilation, message envelopes and guest code bytes.
The short timing samples include scheduling variance.

The [service samples](../../../benchmarks/maturity/services.json) include
three applications, two engines and three client counts. Each pair served
identical response bytes from the same guest artifact. With 12 loopback
clients and 144 reads per group, p95 latency ranged from 10.03 to 14.92 ms.
The 10 ms idle retry, new connections, and request serialization affect
these figures. They do not predict throughput for long-lived remote clients,
mutations or streaming traffic.
