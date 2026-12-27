# Phase 8 storage and Wasm encoding

Baseline `03462d97`, List change `4398aebd`, initial emitter `c2521441`,
selected emitter `d9c8c2a5`. No change to source syntax, ownership,
allocation policy, host ABI, collection layouts or default pass selection.
[Raw samples](phase-8-samples.jsonl) include the separate variants.

## Changes and boundaries

* [List append](../../../crates/memobits-core/src/list_descriptor.rs)
  previously rewrote the data and allocation words and compared blocks on
  every push. With allocated spare capacity it now reads the existing
  address and updates only the length. Relocation computes the address
  once, copies initialized bytes and releases the old block. The allocator
  still tries double then exact capacity. A failed attempt retains the owner.
  Independent review found that a zero-width first append must publish the
  original nonzero slot address even without a block. A [direct test](../../../crates/memobits-wasm/tests/stack.rs)
  checks both pushes, all descriptor words and trapping allocator stubs.
* [Function emission](../../../crates/memobits-wasm/src/emit/function.rs)
  packs adjacent identical local types without changing indices. A single
  terminal block emits directly. Self-edges still require loop labels.
  [Backend tests](../../../crates/memobits-wasm/tests/backend.rs) verify a
  return, the exact unreachable trap, and a self-loop. Frame offset zero
  now emits just the base address.
* The initial emitter also changed multi-block dispatch. In a six-way
  comparison, a 128-element experimental ring took 711 → 766 µs on Wasmi
  with the initial emitter. Restoring explicit program-counter initialization
  and the original block comparison brought it to 691 µs. We retained the
  original dispatch for all functions with edges. The variants separately
  exercised the baseline, append only, packed locals, terminal dispatch
  removal, zero-offset removal and initial emitter.

## Storage results

Release on Linux x86-64, Ryzen 9 9950X, CPU 2, Cargo 1.99.0.
Strip metadata for the microbenchmarks. Use three warmups and ten calls on
each instance, four series per version in mirrored order. Tables give pooled
medians in µs. Each call includes construction and cleanup. Storage and
rotation use unmetered timing with page checks and separate metered fuel.
The map-index and pass probes time metered calls. Compare fuel only within
one engine. The [measurement harness](../../../crates/memobits-cli/tests/alloc_layer/measurement.rs)
records the workload and policy for each storage run.

| Workload | Core bytes | Wasmi µs | Wasmtime µs | Retained pages before and after |
| --- | ---: | ---: | ---: | ---: |
| Fixed Queue, 8 | 3383 → 3072 | 538 → 519 | 119 → 112 | 9 |
| Fixed Queue, 512 | 3384 → 3073 | 573 → 575 | 148 → 147 | 9 |
| Fixed Queue, 20,000 | 3385 → 3074 | 2383 → 2315 | 1171 → 1172 | 9 |
| Growable Queue, 20,000 | 3411 → 3100 | 2329 → 2326 | 1171 → 1171 | 2 |
| Fixed Queue, 32 owned strings | 5068 → 4645 | 971 → 1002 | 377 → 366 | 9 |
| Growable Queue, 32 owned strings | 5094 → 4671 | 981 → 989 | 370 → 370 | 1 |
| Fixed IntMap, 8 rotating keys | 4572 → 4070 | 1139 → 1122 | 180 → 173 | 9 |
| Fixed map replacements and refusal | 5774 → 5195 | 213 → 209 | 35.9 → 34.5 | 2 |

The Queue probe rotates 2,048 times. The 20,000-element fixed case ranged
from 2,296–2,602 to 2,277–2,520 µs on Wasmi and 1,142–1,721 to
1,146–1,266 µs on Wasmtime. Fuel fell from 10,976,351 to 10,471,146 on
Wasmi and 4,960,019 to 4,474,945 on Wasmtime. Append alone used
10,689,797 and 4,651,347 respectively and added ten artifact bytes.
Its 20-call medians were 2,356 and 1,171 µs. The main benefit is reduced
work per append. Wall-time changes depend on the workload and engine.

The matrix deliberately provides eight fixed heap pages plus one initial
page, or up to eight additional growable pages. The separate automatic
sizing test still fits Queue, IntSet and two Lists of 20,000 items each
in five heap pages plus one initial page. A 72,000-byte neighboring List
forces the first List to relocate on its first growth request. Both values
survive relocation and subsequent overflow refusal. The fragment case
retains nine fixed or four growable pages on both versions.

[The traced heap test](../../../crates/memobits-wasm/src/tests.rs) walks
allocation headers and removes unique free blocks after every call.
It found zero live blocks over 259 rounds of four exits per policy.
After warmup both policies retained 19 reusable blocks. The fixed instance
stayed at 18 pages and the growable instance went from 17 to 19. This test
uses a different stack budget. The separate package map probe still counts
290 reserve and 935 release helper entries per policy, including refusals
and empty releases. Neither these calls nor page counts measure peak live
payload. No allocator coalescing was added.

## Representation decision

At 8,192 elements the existing Queue, optional ring, two stacks and
segmented prototypes took 1,129 / 1,616 / 1,247 / 2,967 µs on Wasmi
and 396 / 332 / 174 / 466 µs on Wasmtime. This includes initial fill.
The alternatives have different storage and refusal properties.
The private dense ring's six tests use a modeled allocator. Keep the
current FIFO and its O(n) dequeue. No universal speed or space advantage
was established.

For 128 hit/miss pairs with five keys, the fixed equality scan took
70.5 / 7.7 µs on Wasmi / Wasmtime, versus 68.4 / 6.1 for the application's
chained map and 191 / 18.1 with forced hash collisions. At 256 keys the
same three pairs were 3,931 / 406, 349 / 42 and 12,785 / 1,024 µs.
A hash collision between distinct keys differs from equal identity.
Keep the existing insertion order, key equality and returned-owner
contracts. No index or hash table was added.

The growable 128-key scan ran slower on Wasmtime (161 → 178 µs).
A separate comparison across variants gave 165 → 169 µs. The experimental
512-slot scalar ring (8.9 → 10.4 µs) and 128-element two-stack prototype
(126 → 134 µs) also regressed on Wasmtime in both timing orders. These
are real limitations of the measurements. The prototypes remain unshipped.

## Optional passes

These are individual off → on measurements on the final emitter.
Each fixture triggers its own transformation. Times are metered µs.

| Option | Core bytes | Wasmi | Wasmtime |
| --- | ---: | ---: | ---: |
| `--fold-constants` | 622 → 527 | 46.05 → 36.33 | 3.56 → 2.66 |
| `--dead-code` on a literal branch | 189 → 151 | 0.08 → 0.08 | 0.04 → 0.04 |
| `--inline-comparisons` | 490 → 451 | 41.45 → 33.65 | 5.27 → 3.06 |
| `--fixed-indices` | 583 → 541 | 25.17 → 23.95 | 1.46 → 1.26 |
| `--return-copies` | 402 → 394 | 24.83 → 24.58 | 2.39 → 2.53 |

On the scalar arithmetic case, dead-code removal alone left 622 bytes.
After folding it reduced 527 to 403. Compared with folding alone,
Wasmtime time increased from 2.66 to 2.96 µs. Keep these flags opt-in.
The targeted probes cannot establish a benefit across all programs.

## Applications and equivalence

All three applications returned 42 from source, standalone Core on Wasmi
and Wasmtime, Component on Wasmtime and the same stripped Core file in
Chromium 161.0.8219.4. SHA-256 values are in the sample file. Chromium
medians use 11 alternating batches of 10,000 calls after three rounds
of 1,000 warmups per artifact.

| Application | Core bytes | Chromium ms per batch |
| --- | ---: | ---: |
| Event Replay | 8,201 → 7,230 | 3.9 → 3.8 |
| Stock Ledger | 8,003 → 7,027 | 2.0 → 1.9 |
| Reading Parser | 7,769 → 6,982 | 7.8 → 8.3 |

Three follow-up parser comparisons were 8.5 → 8.4, 8.1 → 8.6 and
8.3 → 8.2 ms. Browser timing is mixed. The size change is consistent.

Across 66 example projects, every default and test artifact shrank.
Default builds totaled 2,274,815 → 2,107,651 bytes and test builds
3,775,544 → 3,467,134. All 132 hashes changed as expected from encoding.
Repeated test builds within a version matched byte for byte.
The 726 commands agreed after excluding artifact hashes and the byte
counts in successful check and build messages. The only nonzero exits
were standalone analysis and ownership on 61 project entries each.
For 547 CLI fixtures, output and exit status matched for both ownership
(181 accepted) and analysis (199 accepted).

## Reproduction

Use separate Cargo target directories for each revision to prevent build
reuse across worktrees. Build with
`cargo build --locked --release -p memobits-cli --bin mb`.
Set `old`, `core` and `new` to the absolute CLI paths for the baseline,
append alone and final version. Use the current harness with a clean
scratch directory in `work`. The equivalence script reserves
`target/equivalence-work`. Use a local available CPU and Playwright
Chromium. The review override is used only in review mode.

```bash
for cli in "$new" "$core" "$old" "$old" "$core" "$new" "$old" "$new" "$new" "$old"; do
  for probe in storage_matrix pass_cost map_index_cost repeated_map_replacements collection_scaling; do
    if [[ "$cli" == "$core" && "$probe" != storage_matrix ]]; then continue; fi
    MEMOBITS_REVIEW=1 MEMOBITS_REVIEW_CLI="$cli" taskset -c 2 \
      cargo test --release --locked -p memobits-cli --test alloc_layer "$probe" -- --nocapture --test-threads=1
  done
done
cargo test --locked -p memobits-wasm --lib repeated_calls_release_all -- --nocapture
cargo test --release --locked -p memobits-wasm --test dense_ring
for v in old new; do
  cli=${!v}
  bash docs/compiler/refactor/guest-alloc-probe.sh "$cli"
  MBBIN="$cli" bash docs/compiler/tools/equivalence.sh "$work/$v" </dev/null
  for p in event-replay stock-ledger reading-parser; do
    "$cli" build --strip --core --project "examples/apps/$p/project.toml" --output "$work/$p-$v.wasm"
  done
done
for p in event-replay stock-ledger reading-parser; do
  node docs/compiler/tools/paired_core.cjs "$work/$p-old.wasm" "$work/$p-new.wasm" 42
done
```

The first 107 JSON lines contain paired engine measurements. Each timing
array contains batches of ten raw nanosecond values, in run order within
each version. The three application lines and parser repeats use milliseconds.
The separate ablation rows have two batches per variant. In those rows
`compact` adds grouped locals to `core`, `direct` also omits the terminal
dispatcher, `pc` is the selected emitter with zero-offset removal, and
`initial` additionally changes multi-block dispatch.

## Local verification

Linux formatting, locked workspace check and all-target Clippy passed.
The workspace passed 2,817 tests in 500.926 seconds including compilation.
CLI and runner without default features passed 1,579 tests. Both profiles
passed the separately selected extended fixed-memory workload and the CLI
smoke run including all 412 guide tests. The existing loan argument-count
and reduced-profile unused mutable binding warnings remain.

Platform parity, five Node tests, four builder tests, Chromium page and
Worker checks, Firefox and WebKit smoke, browser services, notifications,
100 MiB streaming, GPU, media and hardware diagnostics passed. These
browser checks do not establish physical device compatibility.
