# Phase 3 native event transport

The baseline is `7a3921a6`. Fixed-size native argument decoding landed in
`b9caa67e` and typed scalar callbacks in `4166a273`. The existing wire
imports, host grants, limits and compiled artifact format stay compatible.
No guest memory pointer crosses the boundary.

## End-to-end comparison

The [loopback probe](host-measure.py) streamed 80,000 copies of
`101,12\n102,30\n` (1,120,000 bytes) into the real CSV guest. Every timed
and allocation-profiled large run had to return 160,000. Each cell below
uses three warmups and the median of ten new release processes. A separate
glibc memusage process per engine and input counts malloc, calloc and
realloc requests, including startup, runtime and networking. These counts
are neither live objects nor guest allocations.

| Native host | CSV guest | Wasmi ms | Wasmtime ms | Wasmi requests | Wasmtime requests |
| --- | --- | ---: | ---: | ---: | ---: |
| Baseline | Baseline | 532.05 | 148.57 | 3,361,025 | 1,128,433 |
| Fixed arguments prototype | Baseline | 509.04 | 129.90 | 2,240,963 | 8,371 |
| Final | Baseline | 479.06 | 94.53 | 776 | 8,381 |
| Baseline | Cached length | 473.77 | 103.52 | 2,241,025 | 1,128,416 |
| Fixed arguments prototype | Cached length | 458.47 | 91.31 | 1,120,963 | 8,354 |
| Final | Cached length | 446.11 | 64.75 | 777 | 8,386 |

End-to-end elapsed time fell 16.2% on Wasmi and 56.4% on Wasmtime.
Throughput went from 2.01 to 2.39 MiB/s and from 7.19 to 16.50 MiB/s.
The baseline and final time ranges were 523.70–585.41 and 436.12–455.35 ms
for Wasmi, 135.20–172.37 and 59.12–81.20 ms for Wasmtime. These include
process launch, validation, compilation, loopback I/O and shutdown.
The intermediate prototype predates tighter private read arity checks.
Do not attribute each timing difference to a single instruction.

Total requested heap bytes fell from 101,201,665 to 2,636,105 on Wasmi
and 25,063,544 to 7,140,982 on Wasmtime. **Peak heap stayed nearly flat.**
It changed from 1,492,674 to 1,492,418 bytes and from 1,716,381 to
1,717,581 bytes respectively. The final 14-byte control required 663 and
8,299 requests. The large run still allocates for such work as delivery
of event buffers. This is a reduction in allocation frequency.

## Why these changes work

* The [native wire](../../../crates/memobits-runner/src/platform/mod.rs)
  checks slice lengths and value kinds before decoding directly into
  fixed arrays of zero, one, two or eight integers. Reads validate the
  offset once. An empty or out-of-range suffix returns -1. No command
  payload is borrowed beyond the current host call.
* Wasmi 2.0.0's dynamic trampoline clones its boxed parameter/result
  buffer on invocation (`src/func/mod.rs`, HostFuncTrampolineEntity::new).
  The [shared linker](../../../crates/memobits-runtime/src/custom.rs)
  now uses typed callbacks for `() -> i32` and `(i32) -> i32`. Selection
  depends only on the validated signature. Both engines still run the
  registry's argument, callback panic and result checks. Other signatures
  use the existing dynamic path. No unsafe code or global cache was added.
* The [CSV loop](../../../crates/memobits-runner/platform/csv/src/main.mb)
  reads the length once per data event. Both hosts serialize turns and
  keep that event immutable until return. A variable-length stream must
  read the next event's length again. With N bytes across C data events,
  the old loop made 2N + C length and byte calls combined. The new loop
  makes N + C. The controlled replay uses 18 chunks for 1,120,000 bytes.
  Real HTTP chunk counts can differ.

### Packed reads

The [wire helper](../../../crates/memobits-runner/web/platform/wire.mb)
exposes the existing three-byte little-endian word. It can be useful for
binary fields. We tested three CSV implementations on the final host.

| Candidate | Wasmi ms | Wasmtime ms | Wasmtime peak heap B |
| --- | ---: | ---: | ---: |
| Inner loop with remainder and division | 632.38 | 71.69 | 1,922,449 |
| One loop with remaining bytes, mask and shift | 523.09 | 58.56 | 1,874,915 |
| Three expanded byte transitions | 991.93 | 92.84 | 3,841,883 |
| Cached length and indexed bytes, selection trial | 439.38 | 61.36 | 1,717,581 |

The mask-and-shift version was fastest on Wasmtime in that trial.
We retained the simple byte loop for its lower Wasmi cost and smaller
peak heap. The CSV grammar remains two unsigned decimal fields and LF,
without quoting or general CSV support.

## Reproduction

Use Linux x86-64, the locked dependencies, the [baseline build
settings](baseline.md#build-and-measurement-recipe) and Playwright with
Chromium on Node's module path. Set `before` and `after` to absolute release
directories containing mb, mb-runtime and examples/web_descriptor.
The first two labels of each [sample series](phase-3-samples.jsonl)
identify host and guest versions. Old is the baseline, mid is the
fixed-argument prototype and new is the final version. The remaining
series record the guest selection experiments. The historical prototype
sources and binaries are not distributed. The commands reproduce the
baseline and final pairings.

```sh
archive=$(mktemp -d) || exit 1
git archive 7a3921a6 | tar -x -C "$archive"
probe=docs/compiler/refactor/host-measure.py
for release in "$before" "$after"; do
    export MEMOBITS_MB="$release/mb"
    export MEMOBITS_RUNTIME="$release/mb-runtime"
    export MEMOBITS_DESCRIPTOR="$release/examples/web_descriptor"
    if [ "$release" = "$before" ]; then
        python3 -B "$probe" --guest-runner "$archive/crates/memobits-runner"
        python3 -B "$probe" --csv-only
    else
        python3 -B "$probe" --csv-only --guest-runner "$archive/crates/memobits-runner"
        python3 -B "$probe"
    fi
done
rm -r -- "$archive"
```

The original CSV artifact had SHA-256
`8cf7c0849b8d611cd1cb12704438fcf61af9d4c7d6a95272d093c8f05b90610c`.
The cached-length artifact had SHA-256
`f01834440ca03c11500773df6d46866558cd216116f6a5add4d5cc5445b9af61`.
Each version ran unchanged across the three native host builds.

## Local acceptance

The guest change is `74517d2c`. The final [platform suite](../../../crates/memobits-runner/platform/verify.py)
includes the stronger fixture checks at `fff07967`. It ran the same CSV
and binary modules in native Wasmi, native Wasmtime, Chromium page and
Worker. Twelve CSV inputs covered valid rows, missing fields, malformed
bytes, partial records and 64 KiB pull boundaries. The [controlled
replay](../../../crates/memobits-runner/platform/csv-check.cjs) checks all
split points of short inputs, empty EOF, the row cap, command completion
and stream closure. It counted 18 length and 1,120,000 byte imports on
the large input. Its counts describe the controlled split schedule.

The [binary probe](../../../crates/memobits-runner/platform/fixtures/wire-word/src/main.mb)
checked the exact payload 00 ff 80 41 35, every suffix and invalid offsets.
Short, long and corrupted payloads returned -2. Both streaming guests
returned -1 without the stream grant in all four environments. Native
tests additionally cover invalid signatures, callback panic containment,
wrong result types, mode mismatch, forwarding, ranges and byte budgets.

Inventory returned 42 on all four hosts. The baseline and final modules
were 7,985 bytes each. Adding the SDK helper moved source locations in
`memobits.traps`. The artifact metadata and all standard Wasm sections
matched. The two versions therefore have different full digests in the
samples. Within each run native and browser used the same file. Inventory
session medians using the original probe's percentile convention were
15.63 / 16.04 ms (Wasmi), 20.92 / 21.30 ms (Wasmtime), 17.00 / 16.50 ms
(page) and 36.20 / 30.00 ms (Worker). This timer and storage workload
does not establish a general latency gain.

The [local CI sequence](../verification.md#local-and-ci-checks) ran on
Linux x86-64. The workspace passed 2,778 tests. CLI and runner without
default features passed 1,559. The counts overlap. Both configurations
passed the separately selected ignored extended memory test and the
412-test guide smoke run. Format, check and Clippy succeeded. Existing
warnings remain in `loans/check.rs` and the light build of `custom_host.rs`.
The [Web SDK](../../../crates/memobits-runner/web/README.md) smoke tests
passed on Chromium, Firefox and WebKit. Chromium also passed the
[platform checks](../../../crates/memobits-runner/web/platform/README.md#chromium-verification)
including isolated execution, 100 MiB streaming, GPU, media and automated
hardware diagnostics. No physical device verification or remote CI ran.
