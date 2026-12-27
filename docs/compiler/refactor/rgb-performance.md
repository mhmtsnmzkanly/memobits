# RGB Studio performance follow-up

Baseline `f2a8dbd8`. The compiler and browser changes are general. RGB Studio
is a local reference application with a separate trusted package adapter.
It exercises a different path from the public browser platform protocol.
No language, package signature, allocator layout or permission changed.

## Wasm emission

* [Function encoding](../../../crates/memobits-wasm/src/emit/function.rs)
  used to run a compare chain from block zero on each transfer. For 8–256
  blocks it now emits one indexed branch with a trapping default. Each
  forward [edge](../../../crates/memobits-wasm/src/emit/control.rs) exits
  directly to the required label after staging its arguments. Entry and
  backedges still dispatch by block number. These cutoffs bound nesting
  and avoid adding the table to tiny graphs. They are heuristics. A
  [boundary test](../../../crates/memobits-wasm/tests/backend.rs) exercises
  nonzero entry, a backedge and forward jumps at 7, 8, 256 and 257 blocks.
  Enum switches still compare tags. The new table selects basic blocks.
* [Checked arithmetic](../../../crates/memobits-core/src/arithmetic.rs)
  detects carry on unsigned 32-bit addition when the wrapped result is
  smaller than the left operand. Subtraction checks the opposite relation.
  Overwriting that operand would invalidate the comparison, so this case
  keeps widening. Signed narrow operations bias the widened result by
  subtracting the minimum and test one unsigned upper bound. The
  [emitter tests](../../../crates/memobits-wasm/src/emit/arithmetic.rs)
  check output aliases and source traps.
* [List append](../../../crates/memobits-core/src/list_descriptor.rs)
  compares the wide extent with the live allocation before narrowing.
  The growth path still checks the heap ceiling and tries double then
  exact capacity. Byte indices skip multiplication by one. Power-of-two
  capacities use a shift. A separate count check prevents zero-width
  elements from wrapping the descriptor length. Before correction the
  [stub allocator test](../../../crates/memobits-wasm/tests/stack.rs)
  observed reserve success at length one plus 4,294,967,295 and a nonzero
  append slot at maximum length. Both requests now fail without mutation.
  Queue still shifts the tail on removal. No algorithm or layout changed.

## Browser transfer

[Packed reads and writes](../../../crates/memobits-runner/web/platform/transport.mjs)
use explicit shifts for up to three little-endian bytes. An invalid offset
returns −1. Short tails are zero extended. The writer checks the width
before computing the upper bound, so the largest shift is 24.
[Tests](../../../crates/memobits-runner/web/platform/command-buffer.cjs)
cover the boundary words, invalid high bits, negative inputs and quotas.
The bulk forward path and private event snapshots are unchanged.

The [Chromium probe](packed-wire.cjs) calls a Wasm loop through the actual
transport. Each turn reads and writes 262,140 bytes. The timer covers the
whole synchronous step, including command allocation. A byte comparison
runs outside the timer after every turn. Five warmups precede 21 alternating
samples per version. To reproduce with Playwright available, set `old` to
a baseline checkout and run from the new repository root.

```sh
web=crates/memobits-runner/web
node docs/compiler/refactor/packed-wire.cjs "$old/$web" "$web"
node --test "$web/platform/command-buffer.cjs"
node "$web/platform/platform-regression.cjs"
```

On Chromium 161.0.8219.4 the median step fell from 6.8 to 3.5 ms for
one-byte writes, 2.7 to 2.2 ms for two and 3.0 to 1.7 ms for three.
These are local CPU measurements. A real browser turn may also pay for
Worker messaging, decoding and drawing.

## Collections

Use the same release [measurement harness](../../../crates/memobits-cli/tests/alloc_layer/measurement.rs)
for both CLIs with stripped Core artifacts. Run on one CPU with three
warmups then ten calls per instance. The order was old, new, new, old,
new, old, old, new. The table uses pooled medians in microseconds over
40 calls per engine and revision. Each call includes construction and
cleanup. The measurements combine all compiler changes. They do not
isolate the cost of a single List operation.

| Workload | Wasmi µs | Wasmtime µs | Retained pages both |
| --- | ---: | ---: | ---: |
| Fixed Queue, 8 | 541 → 299 | 119 → 109 | 9 |
| Fixed Queue, 512 | 573 → 348 | 142 → 137 | 9 |
| Fixed Queue, 20,000 | 2,336 → 2,060 | 1,183 → 1,164 | 9 |
| Growable Queue, 20,000 | 2,327 → 2,029 | 1,167 → 1,155 | 2 |
| Fixed Queue, 32 strings | 1,044 → 684 | 368 → 374 | 9 |
| Growable Queue, 32 strings | 1,011 → 672 | 362 → 358 | 1 |
| Fixed IntMap, 8 rotating keys | 1,116 → 688 | 182 → 137 | 9 |

The fixed 20,000-element case uses eight heap pages plus the initial page.
It performs 2,048 rotations. Moving the tail still dominates large queues.
The separate map reuse probe kept 290 reservations and 935 releases under
both allocation policies. No page counts increased. The fragmented List
fixture grew by 18 bytes. The fixed string queue was slightly slower on
Wasmtime. Small differences can be noise.

**Fuel is an independent limit.** On the fixed 20,000-element case Wasmi
charged 10,471,146 → 11,437,431 units despite lower elapsed time.
Wasmtime charged 4,474,945 → 2,908,084. A previously just-sufficient
Wasmi budget may now exhaust earlier. Recheck metered workloads after
recompilation. Host budgets have not been raised.

With `old_cli` and `new_cli` pointing to absolute paths and the same CPU
available, repeat the following in the order above.

```sh
for cli in "$old_cli" "$new_cli" "$new_cli" "$old_cli" "$new_cli" "$old_cli" "$old_cli" "$new_cli"; do
  MEMOBITS_REVIEW=1 MEMOBITS_REVIEW_CLI="$cli" taskset -c 2 \
    cargo test --locked --release -p memobits-cli --test alloc_layer storage_matrix -- --nocapture --test-threads=1
done
```

For three smaller programs, the [paired Chromium probe](../tools/paired_core.cjs)
ran 11 alternating batches of 10,000 calls after three warmup rounds.
Event Replay went from 3.8 to 3.4 ms, Stock Ledger from 2.0 to 1.8 ms
and Reading Parser from 8.3 to 4.4 ms. All returned 42.

## RGB Studio

Eight local library builds with `--lib --core --strip` totaled
252,594 → 224,199 bytes (−11.2%). Seven shrank. The small probe grew
2,846 → 2,877 bytes. The original CLI reproduced all eight baseline
binaries byte for byte. Compiler wall time was outside the measurements.

One new Chromium process per 4096 × 4096 job. Medians of three runs per
version with interleaved order and the same synthetic photos, defaults
and palette checks. The Worker timer starts after preparing inputs and
includes startup and validation. Generation excludes startup and optional
palette verification. RSS is the peak change in the sum of renderer RSS
sampled every 10 ms relative to the idle page. Shared mappings, collection
and sampling can affect this estimate. It is separate from guest pages.

| Generator | Worker ms | Generation ms | Guest pages both | Renderer RSS delta MiB |
| --- | ---: | ---: | ---: | ---: |
| sequential | 335 → 279 | 160 → 135 | 1,073 | 149 → 150 |
| mirror_tiles | 315 → 277 | 147 → 138 | 1,073 | 154 → 153 |
| random_grid_lines | 210 → 177 | 190 → 155 | 1,052 | 147 → 150 |
| photo_grid_lines | 276 → 213 | 252 → 187 | 2,092 | 280 → 226 |
| truchet_halftone | 1,456 → 794 | 1,429 → 771 | 2,050 | 274 → 222 |
| quadtree_mosaic | 300 → 262 | 277 → 239 | 1,038 | 287 → 288 |
| allrgb_photo | 1,676 → 933 | 1,508 → 805 | 2,069 | 284 → 223 |

With the new Wasm and the old adapter, Worker times for photo grid,
halftone and AllRGB photo were 234, 818 and 976 ms. Their corresponding
RSS changes were 286, 275 and 282 MiB. The extra saving comes from a
local Worker donating its whole, fixed-length input buffer for a validated
RGBA result of the same size. That avoids allocating one 64 MiB host
buffer per eligible frame. Both guest boundary copies remain. Direct
callers retain their inputs by default. The adapter never exports a view
of guest memory. The application and adapter remain local to the studio.
Building a standard Memobits application does not install that adapter.

[Raw samples](rgb-samples.json) use nanoseconds for storage arrays and
milliseconds for application and transport timings. Storage keys encode
growable status, fixture index and workload. Wire arrays are ordered old
then new. Each RGB row lists Worker ms, generation ms, guest pages and
RSS delta MiB. The `code` variant retains the baseline adapter.

## Verification

On Linux, the locked workspace passed 2,821 tests and the CLI and runner
without default features passed 1,579. Both configurations passed the
separately selected extended fixed-memory test and the 412-test guide
smoke check. All 66 documented projects matched across source, Wasmi and
Wasmtime. Formatting, check and Clippy completed. Existing warnings remain
for the ownership checker argument count and a light-only mutable binding.

The public browser checks included seven command buffer tests, 22 isolated
checks, Worker lifecycle, offline reload, persistence, notifications,
advanced APIs, a 100 MiB stream, browser GPU, media and hardware diagnostics.
These are automated checks without physical peripheral validation.

The studio passed 25 package tests, stress and sorting probes, rejection
and donation checks and the extracted bundle test. All 17 default frames
at 4096 × 4096 matched the original implementation byte for byte. Ten
AllRGB frames each contained 16,777,216 distinct colors. Eight additional
configurations matched. UI cancellation and PNG and WebP export passed.
Exact smoke generation took 86.554 seconds versus a prior single local
run of 246.804 seconds. The original application took 56.432 seconds in
the new comparison. These single observations are separate from the
three-run medians.
