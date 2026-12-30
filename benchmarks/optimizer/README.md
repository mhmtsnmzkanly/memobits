# Automatic optimizer measurements

For editor work on changed declarations, see the [signature edit
checks](../../docs/development/syntax-reuse.md#editor-revisions). The source-size
probe and application fixtures measure the release compiler's live session.

See [dependency-based verification](dependencies.md),
[incremental verification measurements](verification.md),
[profile-guided builds and function cache measurements](pgo.md)
and the [release cost model comparison](release.md).
The following historical measurements predate cost scoring. The current
harness adds dense dispatch and sparse return probes and uses longer warm-ups.

Compare the default CLI from `4ceb8b0e` with the [automatic planner](../../docs/compiler/optimization-planner.md)
enabled. Each cell shows baseline → optimized. The seven local probes and
[task-flow](../task-flow/src/main.mb) use the same fixed one-page heap
configuration. The default output of the new compiler matched the old
compiler byte for byte on all eight programs. Each optimized rebuild also
matched. Source, both Core engines and Component returned `Ok(42)`.

## Build and memory

Median of five fresh CLI processes after one warm-up per side, alternating
order. Wall time includes process startup and output. Peak RSS is GNU
time's maximum resident set per process. Pages count all exported linear
memory including static data and stack in 64 KiB units. Both variants kept
the same page count through every measured run on every engine. This
does not measure live heap bytes, allocation count or host engine RSS.

| Program | Core bytes | Build ms | Compiler RSS KiB | Pages on both |
| --- | ---: | ---: | ---: | ---: |
| call | 828 → 684 | 10.45 → 11.37 | 31988 → 33024 | 17 |
| collection | 2431 → 2408 | 12.72 → 15.98 | 31912 → 32696 | 18 |
| dispatch | 1571 → 1563 | 11.81 → 11.31 | 32300 → 33068 | 17 |
| loop | 1255 → 1251 | 11.78 → 11.85 | 32008 → 32928 | 17 |
| repeat | 1234 → 1164 | 10.45 → 11.3 | 32260 → 32792 | 17 |
| scalar | 1103 → 988 | 10.69 → 11.81 | 32004 → 32792 | 17 |
| text | 2292 → 2156 | 11.56 → 12.97 | 31932 → 32896 | 18 |
| async | 83846 → 82077 | 496.38 → 500.6 | 38892 → 39552 | 18 |

## Warm execution

Median microseconds per call. Native timings exclude startup and result
checks. Two warm-ups precede 21 alternating samples per side, reduced to
five for Wasmtime task-flow. Chromium 161.0.8219.4 includes JS result checks
inside each batch of 4,096 calls (16 for task-flow). Two warm-up batches
precede 11 alternating samples. Each environment reuses its instances.
Compare within columns. Browser timer resolution and JIT behavior limit
the significance of small differences.

| Program | Wasmi | Wasmtime | Chromium page | Chromium Worker |
| --- | ---: | ---: | ---: | ---: |
| call | 11.201 → 7.665 | 2.826 → 2.735 | 0.586 → 0.610 | 0.635 → 0.659 |
| collection | 21.691 → 20.449 | 3.216 → 3.327 | 1.611 → 1.416 | 1.660 → 1.489 |
| dispatch | 21.130 → 21.100 | 268.409 → 268.478 | 2.930 → 2.930 | 2.979 → 3.027 |
| loop | 16.842 → 14.808 | 2.054 → 1.984 | 1.367 → 1.270 | 1.489 → 1.489 |
| repeat | 22.232 → 18.956 | 2.174 → 2.174 | 1.074 → 1.099 | 1.172 → 1.123 |
| scalar | 18.254 → 16.601 | 2.024 → 2.024 | 1.392 → 1.318 | 1.465 → 1.367 |
| text | 144.995 → 78.369 | 10.910 → 6.212 | 7.446 → 4.199 | 7.861 → 4.175 |
| async | 7526.651 → 7332.133 | 71846.442 → 71404.566 | 943.750 → 1018.750 | 943.750 → 987.500 |

Repeated prefix scans improved across all four environments. Inlining
helped Wasmi more than Chromium. List observations cost slightly more on
Wasmtime. Task-flow produced a smaller module and took longer on Chromium.
The four-arm dispatch probe retains a comparison chain after an earlier
table trial slowed Wasmi. The planner remains opt-in. These are local
debug-profile observations without fuel metering or confidence intervals.
They do not establish release throughput or savings for arbitrary programs.

## Reproduce

Use a Linux checkout with GNU time, Python 3 and Node with Playwright
and its Chromium installation available to the script. Build and save
the baseline CLI separately with the same Cargo settings. Run from the
new checkout with an empty temporary output directory.

```sh
export CARGO_PROFILE_TEST_DEBUG=0 CARGO_PROFILE_DEV_DEBUG=0 CARGO_INCREMENTAL=0
cargo build --locked --profile test -p memobits-cli
probes=$(mktemp -d)
python3 benchmarks/optimizer/build.py /path/to/old/mb "$probes"
MB_OPT_PROBES="$probes" cargo test --locked -p memobits-cli --test optimization_measure -- --nocapture
node benchmarks/optimizer/browser.cjs "$probes"
```

Both harnesses read the same Core files. The browser shares compiled
modules with the Worker. The digests below identify the measured files.

| Program | Baseline SHA-256 | Optimized SHA-256 |
| --- | --- | --- |
| call | `02ca7a0a43192ac7860102c90d502a6f19dcaa93458c723fee6d150598ceaaef` | `326047f983fcfdb63d7b174719aebe2bf2362dca6370870ee35cea9a3044490e` |
| collection | `44b0e6bd197068072b0b326ffb5f1ad04ae7e28dca639cd09ba941757f8bd0d9` | `996d5c9f7498ab44c009a24e38d2be25e887073781d90848e56b4da5d9dc6164` |
| dispatch | `fc6d6bf2dcc43b31bebdda9c473eccdf0c15110179851eb8436d00d29ea78625` | `276991bb2754dc08f8b4016cfab7144bd479c97158a1672c0ef0f6058dff5ecc` |
| loop | `42e2c7fb2d944ec36d768f3cd6f32a5c8ebf0a80c0fdfc5f3c96866fbc4a840a` | `e878ec0f77d8e11df77e015aca1061661c9309414bfa7e5b5b2e0df1974ffaf3` |
| repeat | `79d1e9bdd6d97f55f3cf6f5d7a5d1e849483979f8d0d9ee0c44eed85c03c4c49` | `54514a2ddd7f764ad1397c5f9fe886847b9139e838e2c6362db9dfb59f0a5607` |
| scalar | `556362233e17f443954ca5b89dc0e08bf5b2bbb65d2cefe3d683d6bb1df5bcc4` | `4a60990e8f6b7e7761b158f6295b5d17630df13cae4e3375522cb2dcbc32cdcb` |
| text | `ffbac137bce7a8177995c00b4b48646f653808080974b5fc1e6e4c852bd5aff6` | `ad254725858138b0c19f6bfb5d401f0234a6843a6a5b665015e710f1fa0f8631` |
| async | `d5f85dc27961c22ec50c6b509d0575198d8eae0ef91b572bc2b0c8a9ea078e0a` | `ed5adc058210a514151d0066c83e82c5bc1322d7335d93d8257f17efe41323c0` |
