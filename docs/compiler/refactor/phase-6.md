# Phase 6 browser buffers and Worker delivery

Compared baseline `5eef809f` with `c67bab2c` and `06c28164`. This
changes the browser platform SDK. The scalar wire ABI, memory limits,
permissions, generated guest Wasm and native runtime are unchanged.
Rebuild the web distribution to include the updated SDK files.

## Ownership and cancellation

* [Broker](../../../crates/memobits-runner/web/platform/broker.mjs)
  takes one ordinary, exact byte snapshot at event creation. Calling
  `slice` on a subclass could previously return an alias. The queue now
  owns the snapshot and subtracts its length before dispatch.
* [Session](../../../crates/memobits-runner/web/platform/session.mjs)
  transfers a nonempty event buffer on Worker dispatch. The
  [Worker](../../../crates/memobits-runner/web/platform/worker.mjs)
  transfers the finished, private command buffers in a single batch.
  Empty binary events retain their mode. Page mode consumes local snapshots.
  Closing during direct startup also closes a late transport.
* [Transport](../../../crates/memobits-runner/web/platform/transport.mjs)
  reserves no payload at begin. A first forward writes into an exact
  private buffer. On scalar pushes a turn can reuse up to 256 bytes of
  scratch. Starting each command at one to three bytes instead would cause
  repeated growth on packed writes. Growth respects both command and turn
  bounds. Text decodes only the used range. Binary output copies scratch
  or excess capacity into exact buffers before dispatch. A full scratch
  buffer must still be copied because later commands can overwrite it.
  A finally block drops event and scratch references even on failure.

Caller views, shared memory and Wasm memory never enter a transfer list.
A concurrent producer needs synchronization during the snapshot. Session
deadlines still require Worker mode for synchronous guest code. Queue
snapshots preserve FIFO across handle reuse. Existing handle validity
checks apply when operations execute. See the [transport contract](../../../crates/memobits-runner/web/platform/transport.md).

## Per-turn payload storage

The [Chromium probe](browser-turns.cjs) runs generated Wasm through the
real broker event path, session, transport and application Worker. It
exposes a test event source and replaces command dispatch with a checking
sink. Accounting and timing run in separate pages. The accounting hook
counts explicit nonempty Uint8Array storage requested by constructors
and slices, excluding views. It also counts binary bytes on step and batch
messages and in transfer lists. The following results apply to page and
Worker unless marked otherwise.

| One turn | Before bytes | After bytes | Before / after nonempty buffers |
| --- | ---: | ---: | ---: |
| 128 empty commands | 32,768 | 0 | 128 / 0 |
| 128 one-byte text commands | 32,896 | 256 | 256 / 1 |
| 128 text commands of 255 bytes each | 65,408 | 256 | 256 / 1 |
| 128 binary commands of 255 bytes each | 65,408 | 32,896 | 256 / 129 |
| 64 KiB event and one full binary forward | 262,400 | 131,072 | 5 / 2 |
| 1 MiB event and one full binary forward | 4,194,560 | 2,097,152 | 5 / 2 |

For a full forward of N bytes, the old event path requested 2N for
snapshots and the command path requested 256 + 2N for staging, growth
and final slicing. The new path requests N for each. During finish the
old transport could hold the input, staging and final copy together
(3N). The new exact forward needs input and output (2N). This is a live
payload model. The probe does not measure peak process memory, GC, JS
objects, text codec storage, guest pages or browser-internal copies.

Worker messages still carry 2N binary bytes for a full round trip. Those
2N bytes now use transfer lists. The baseline used structured cloning for
all 2N. Page mode sends no Worker messages. Neither direction requires
detaching the original event source. This still involves a source snapshot
and a forward copy.

## Latency

[Samples](phase-6-samples.jsonl) were recorded with Chromium 161.0.8219.4
on Linux. Each row uses the same generated Wasm hash across modes and
versions. For each case the timed runs used baseline, candidate, candidate,
baseline sessions, then the reverse. Each session discards five turns and
keeps 30, giving 120 turns per version and mode. Times start at event
emission and end at delivery of the completed result. They include browser
scheduling. In this harness page timers commonly took around 4 ms even on
empty commands. Compare versions within a mode.

| Work per turn | Page p50 before → after (ms) | Page p95 | Worker p50 before → after (ms) | Worker p95 |
| --- | ---: | ---: | ---: | ---: |
| 128 empty | 4.3 → 4.3 | 4.6 → 4.4 | 0.4 → 0.3 | 1.0 → 1.0 |
| 128 single-byte text | 4.3 → 4.3 | 4.6 → 5.0 | 0.4 → 0.3 | 1.1 → 1.0 |
| 128 packed text | 4.8 → 4.7 | 5.5 → 6.7 | 0.9 → 0.8 | 1.5 → 1.1 |
| 128 packed binary | 4.7 → 4.7 | 5.6 → 5.9 | 0.8 → 0.8 | 1.2 → 1.6 |
| 64 KiB forward | 4.2 → 4.1 | 4.3 → 4.2 | 0.3 → 0.1 | 0.4 → 0.2 |
| 1 MiB forward | 5.1 → 4.6 | 5.5 → 5.0 | 4.1 → 1.0 | 10.4 → 1.4 |

Both packed cases use 85 three-byte pushes per command. Some small-command
tails increased, particularly page text and Worker binary. The page text
p95 rose in the second series only. Treat the large-buffer result as
specific to this workload and browser.

A further control kept the new transport and changed only Worker batch
delivery. It omitted transfer-list entries below 1,024 bytes in batches
of 16 or more commands. For 128 binary commands of 255 bytes each, five
alternating four-session blocks gave 300 turns per variant. Transfers
took 0.8/1.6 ms p50/p95 versus 0.8/1.2 ms with cloning. Cloning would
request another 32,640 bytes of logical payload copies per batch. The
implementation retains transfers for all nonempty binary commands.
A threshold based on one batch size and browser would need a broader
latency and memory comparison.

The [inventory app](../../../crates/memobits-runner/platform/inventory)
used the normal broker, local endpoint and identical guest SHA-256
`cc89c964edb41b2cf29de6ebac87db26d31e8925a19a6d398627982721507ca3`.
Each five-turn session returned 42. After five warmups, 30 sessions per
build yielded page p50/p95 of 16.5/19.2 → 16.4/20.3 ms and Worker
35.4/45.6 → 33.2/38.1 ms. Startup, storage and network are included.

## Reproduction

Use Node with Playwright and Chromium available. From the candidate root
with a disposable baseline tree and no changes to either SDK, run the
following commands. The first argument to the turn probe is side 0. The
sample file maps sides back to the original revisions in both runs.

```bash
old=$(mktemp -d)
git archive 5eef809f | tar -x -C "$old"
p=docs/compiler/refactor
web=crates/memobits-runner/web/platform
node --test "$web/command-buffer.cjs"
node "$web/platform-regression.cjs"
node "$p/browser-turns.cjs" "$old" .
node "$p/browser-turns.cjs" . "$old"
cargo build --locked --release -p memobits-cli -p memobits-runner --bins --example web_descriptor
for tree in "$old" "$PWD"; do
  PYTHONPATH="$p" python3 -B - "$tree" <<'PY'
import runpy, sys
from pathlib import Path
tools = runpy.run_path("docs/compiler/refactor/host-measure.py")
tools["run"]("inventory", Path(sys.argv[1]) / "crates/memobits-runner")
PY
done
rm -r -- "$old"
```

## Validation

* The locked workspace suite passed 2,807 tests. CLI and runner without
  default features passed 1,574. The separately run extended fixed-memory
  workload and 412 guide tests passed in each configuration. Formatting,
  check and Clippy passed with the existing loan checker argument-count
  warning and a light-only unused mutable binding in a CLI test.
* Five [command tests](../../../crates/memobits-runner/web/platform/command-buffer.cjs)
  cover malformed UTF-8, quotas, empty events, 255/256/257-byte boundaries,
  repeated writes and mixed push/forward sequences. The [Chromium regression](../../../crates/memobits-runner/web/platform/transfer.cjs)
  observes sender detachment, independent outputs, caller mutation, shared
  and guest subviews, growing Wasm memory, post failures, startup and queued
  cancellation, overflow, repeated close and handle reuse. The [system test](../../../crates/memobits-runner/web/platform/system.cjs)
  checks that stale bindings cannot update reused handles.
* Cross-host verification, isolated Worker tests, Chromium, Firefox and
  WebKit smoke, packaging, service, shell and advanced suites passed.
  The stream test delivered 104,857,600 bytes. GPU, simulated media and
  hardware diagnostics passed. No physical peripherals were tested.
