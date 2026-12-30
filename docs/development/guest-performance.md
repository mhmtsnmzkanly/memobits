# Scalar assignments and collection searches in Core Wasm

The release reference is the compiler at `56d01400` (executable stamped
`7134e76a`). Both Linux x86-64 compilers used the same CLI defaults and
unchanged application sources. The [measurements](../../benchmarks/development/guest-pairs/linux.json)
include both executable hashes, individual samples and all nine artifact hashes.
This comparison covers two local fixtures outside the tracked repository.

A scalar expression followed immediately by an assignment used to write a
temporary, read it and then set the binding. For example, `let y := x + 2;`
can write its result directly. The backend counts all uses, including
terminator operands. It retains frame stores, checks and multi-use values.
For adjacent single-use updates to unframed locals, addition, subtraction,
multiplication, division and remainder can also overwrite an input after
consuming it. This applies to integers through 32 bits and both floats.
Unsigned 32-bit addition and subtraction preserve the original left input
for carry and borrow checks. Wide integer checks and power loops retain
separate temporaries when the destination aliases an operand.
This adds an operand scan to baseline generation. The planner, optimization
defaults and public interfaces are unchanged.

List insertion keeps the destination address on the Wasm operand stack
across the optional tail copy. Primitive removal uses the slot address
directly for the load and retains it for the shift. Aggregate removal
still copies into owned frame storage first. See the [current comparison](../compiler/refactor/README.md#release-comparison)
for the mixed-size reuse and List workloads.

For primitive List searches, `items.index_of(key)` and `items.contains(key)`
now read length and data address once into existing scratch locals.
The loop cannot call user code or change the descriptor. An empty list
reads the address field but never reads payload memory. Fixed array
lengths remain immediate. The [backend tests](../../crates/memobits-wasm/tests/backend.rs)
and [search regression](../../crates/memobits-wasm/tests/list_search.rs)
inspect Wasm operations and exercise runtime behavior. These changes do
not alter allocator policy, element layout or refusal semantics.

## Measurements

Run with the two absolute release CLI paths, both optional application
trees under `.local-design`, their existing vendored adapters and Playwright
Chromium. The script copies both trees to a temporary directory. It uses
the fixture versions of `tools/bench.cjs` and `tools/compare.cjs`.

```sh
python3 -B benchmarks/development/guest-pairs/run.py "$before/mb" "$after/mb"
```

Chromium 161.0.8219.4 generated 4096-square frames with four fresh processes
per side and pattern in alternating order. The medians include a renderer
RSS delta sampled every 10 ms. This estimate can miss peaks. Times in this
run varied substantially. The repeatable result is smaller guest code.
The eight stripped RGB libraries totalled 224,199 → 220,919 bytes.

| Pattern | Generation ms | Worker ms | Guest pages, both | Renderer delta MiB |
| --- | ---: | ---: | ---: | ---: |
| Sequential | 281 → 147 | 661.5 → 389 | 1,073 | 150.5 → 145 |
| Mirror tiles | 148 → 203 | 403.5 → 429.5 | 1,073 | 149.5 → 141 |
| Random grid | 302 → 209 | 347.5 → 287.5 | 1,052 | 151.5 → 148 |
| Photo grid | 360 → 224 | 481 → 282.5 | 2,092 | 225 → 224.5 |
| Truchet | 1,230.5 → 1,109.5 | 1,370 → 1,184.5 | 2,050 | 222 → 222 |
| Quadtree | 498.5 → 298 | 591 → 366 | 1,038 | 286.5 → 284.5 |
| AllRGB photo | 1,236 → 1,115 | 1,532.5 → 1,247.5 | 2,069 | 219.5 → 222 |

Gelgit V2 shrank from 136,327 to 135,649 bytes at 17 observed pages.
For each starting order 38,436 steps and 768 batch boundaries matched
across 24 seeds. Each timed sample averaged ten simulation runs of 100
ticks after four warmups. Over 20 alternating rounds individual ticks
cost 3.70 → 3.545 ms per 100 in the first comparison and 3.49 → 3.56 ms
in the second. Groups of ten measured 0.40 → 0.37 ms and groups of 100
measured 0.08 → 0.07 ms across the two processes. These mixed results
do not establish a general simulation speedup.

Median uncached build wall time (two warmups, 16 samples, alternating
order, including launch) increased from 43.32 to 44.48 ms for Gelgit
and from 16.45 to 17.26 ms for RGB art. The pairs do not isolate the cost
of the extra scan. A cold compiler and a guest running in a browser have
separate costs.

## Independent repeat on the integrated compiler

The [second full run](../../benchmarks/development/guest-pairs/linux-integrated.json)
used the extracted Linux default compiler from `37a1e6ee` and the same
reference, fixture files, browser, four alternating pairs and inputs.
All nine artifact hashes on each side matched the corresponding first
run. The earlier correctness run compared 17 full 4096-square RGBA
frames byte for byte against the JavaScript reference with zero differing
bytes, verified 16,777,216 unique colors on each of ten applicable
patterns and decoded PNG and WebP. Gelgit passed 40 source tests, the
desktop and narrow browser scenarios, and save recovery checks.

| Pattern | Generation ms | Worker ms | Guest pages, both | Renderer delta MiB |
| --- | ---: | ---: | ---: | ---: |
| Sequential | 131 → 134 | 270.5 → 284.5 | 1,073 | 141 → 151 |
| Mirror tiles | 134.5 → 149.5 | 360 → 280.5 | 1,073 | 141.5 → 145 |
| Random grid | 192 → 142 | 235 → 163 | 1,052 | 142.5 → 142 |
| Photo grid | 250.5 → 170.5 | 297.5 → 192 | 2,092 | 225 → 224.5 |
| Truchet | 928.5 → 746 | 997.5 → 769 | 2,050 | 222 → 223 |
| Quadtree | 284 → 215 | 332 → 241 | 1,038 | 280 → 290 |
| AllRGB photo | 890 → 824 | 1,042 → 952 | 2,069 | 223 → 222.5 |

Five patterns had lower generation medians in both full runs. The
renderer deltas moved in both directions despite equal guest page
counts. For Gelgit the two starting orders measured 3.425 → 3.46
and 3.44 → 3.43 ms per 100 individual ticks. Groups of ten measured
0.37 → 0.36 ms, groups of 100 measured 0.07 → 0.07 ms and both guests
used 17 pages. All 38,436 steps and 768 batch boundaries agreed in
each ordering. The median build times were 43.64 → 44.18 ms for Gelgit
and 16.36 → 16.63 ms for RGB art. These are small local build costs.
The measurements do not isolate the effect of an individual pass.

### Check the two inconsistent patterns

For [16 additional pairs](../../benchmarks/development/guest-pairs/linux-focus.json)
use the same command with `--pairs 16 --patterns sequential mirror_tiles`.
The samples are in chronological pair order on each side.

| Pattern | Generation ms | Median paired change ms | Faster / tied / slower | Worker ms | Renderer delta MiB |
| --- | ---: | ---: | ---: | ---: | ---: |
| Sequential | 140.5 → 136.5 | −4.5 | 10 / 1 / 5 | 283.5 → 276.5 | 143 → 150 |
| Mirror tiles | 140.5 → 140.5 | +2.5 | 3 / 2 / 11 | 283 → 283.5 | 150 → 140 |

The paired change is the median of the differences within the same
round. The two separate medians can coincide even with an imbalance in
paired differences. Both workloads used 1,073 guest pages. The initial
large Mirror tiles gap did not repeat at the same size. The frequency
of slower samples still warrants investigation before claiming improved
throughput on that pattern. The focus run also repeated the simulation.
Both orders were slightly slower for individual ticks, 3.43 → 3.465 and
3.475 → 3.525 ms per 100. Groups of 100 stayed at 0.07 ms.

## Implementation limits

A generic vector rewrite must preserve lane order, the first failing
operation, partial tails and the target's feature set. Wasmi 2.0.0
declares SIMD as a separate feature. The [runtime](../../crates/memobits-runtime/Cargo.toml)
uses its defaults. Keep portable scalar output until a separately tested
target policy exists. No speculative allocator elision or automatic
inlining was enabled. These can change fixed-memory or stack failures.
