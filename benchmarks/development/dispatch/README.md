# Isolating dense dispatch

Use Linux, stable Rust, Python 3, GNU time, and Node with Playwright and
Chromium Headless Shell for the browser run. Run sequentially from the
repository root. Keep 40 GiB free throughout. Use a scratch directory
outside the checkout. The two compilers share a Cargo target directory.
A previous scratch release target can replace `$d/target` to reuse build
dependencies. Keep the ordinary target separate.

```sh
d=$(mktemp -d)
python3 -B benchmarks/development/dispatch/build.py "$d/tools" --target "$d/target"
python3 -B benchmarks/development/dispatch/probes.py "$d/tools" "$d/results"
MB_HELD_OUT_PAIRS="$d/results/pairs" cargo test --locked --release --target-dir "$d/target" -p memobits-cli --bin mb held_out_calls
MB_OPT_PROBES="$d/results/pairs" cargo test --locked --release --target-dir "$d/target" -p memobits-cli --test optimization_measure -- --nocapture > "$d/native.txt"
node benchmarks/optimizer/browser.cjs "$d/results/pairs" > "$d/chromium.txt"
```

The builder copies the current Cargo manifests, lockfile and crates once,
then changes just the branch-table guard in the [terminator emitter](../../../crates/memobits-wasm/src/emit/control.rs)
for the first build. The second build restores that source before compiling.
The temporary source copy is removed on exit. Keep build.json with results.
It identifies the checkout HEAD, original emitter hash and both executable
hashes. Use a clean checkout when attributing results to a revision.

## Reading the pairs

In each dispatch pair, before disables direct dense dispatch and after uses
the existing [five-arm cutoff](../../../docs/compiler/optimizer-dispatch.md).
Both compilers use `--optimize`. Fallthrough, scalar forwarding, planner
and all other settings remain the same. The ordinary encoder is checked
for identical bytes separately. Each side must rebuild deterministically
and agree with the ordinary encoder's output on Wasmi and Wasmtime. A
one-unit fuel budget must fail without output on each engine. This checks
exhaustion, without estimating fuel used.

- The four-arm and scalar probes are byte-identical controls. Five and six
  arms must change. The two skewed six-arm probes call the first or last
  arm 25 times out of 30 per iteration. Compare within a pair because
  different variants carry different payloads.
- The [task-flow](../../task-flow/src/main.mb) probe exercises generated
  polls. Equal bytes indicate a control even for a task or application.
- The [log analyzer](../../../examples/apps/log-analyzer/README.md) uses
  six log levels and requires console output. Its separate fresh-process
  samples include startup, compilation, execution and output capture.
  Only this application has a console grant. It never runs in training.
- The **pgo** pair uses the same production compiler on both sides.
  It compares static planning with an import-free entry-count profile on
  the [positive ReuseScalar fixture](../../../crates/memobits-cli/tests/profile.rs).
  Training is timed separately. The driver primes a cache then changes
  the input and requires stale-profile rejection with no artifact. This
  measures same-input reuse. The profile binds to the program, and the
  CLI runs a deterministic zero-argument entry with no imports. No
  held-out input generalization is established by that pair.
- The **held** pair uses the [compiler test](../../../crates/memobits-cli/src/training.rs)
  to train main and emit a separate root from the same immutable program.
  The trainer sees 513 calls to twice and zero calls to the second root.
  That root checks 64 calls with a different multiplier. This is a library
  experiment. It neither relaxes CLI profile identity nor adds an entry.

Each results JSON records 11 alternating fresh-process samples per side
after three warmups as pairs of wall milliseconds and peak RSS KiB.
The [native](../../../crates/memobits-cli/tests/optimization_measure.rs)
and [browser](../../optimizer/browser.cjs) harnesses measure only the
import-free pairs. They reuse instances and check Ok(42) and memory pages.
Native uses 21 alternating calls after three warmups. Chromium uses 11
alternating batches after three warmups, with 16 calls for task-flow
and 4096 for the others. Retain raw samples outside the checkout and
report spread as well as medians. No compiler default changes here.

For CLI cost, build both release versions without editor instrumentation.
Set OLD and NEW to absolute mb paths. Use a fresh output path.

```sh
python3 -B benchmarks/development/dispatch/trace.py "$OLD" "$NEW" "$d/trace"
```

The three-way comparison rotates reference, current and current with
explanations. Each cell has 31 measured fresh processes after three
warmups. It checks artifact identity on every build and reproducible
explanations for each project. Times include startup and output writes.

## Linux x86-64 results at b90f02ec

Times below are median wall milliseconds with p95 in parentheses for
fresh CLI optimized builds. The comparison uses the R9 release-profile
CLI as reference. All three paths produced identical bytes in every
trial. Median peak RSS stayed within 256 KiB of the reference.

| Project | Reference | Current, trace off | Current, trace on |
| --- | --- | --- | --- |
| Event Replay | 18.24 (21.52) | 17.87 (23.44) | 18.02 (20.62) |
| Stock Ledger | 16.22 (18.33) | 16.01 (17.98) | 16.32 (17.94) |
| N-body | 34.25 (44.20) | 34.76 (39.89) | 34.63 (42.24) |
| Guide | 22.33 (25.73) | 22.38 (24.52) | 22.40 (26.21) |

For warm execution each cell gives the percent change in median time
on the first run and a second run with before/after files exchanged.
Both numbers use the same direction, positive means slower. Chromium
161.0.8219.4 ran the same bytes as the native harness. The page counts
remained 17 except for async at 18. Only the two PGO cases compare
static planning with entry weighting. All others isolate the dense
dispatch gate, including byte-identical arms4 and scalar controls.

| Input | Byte change | Wasmi | Wasmtime | Page | Worker |
| --- | ---: | ---: | ---: | ---: | ---: |
| arms4 | 0 | -0.0 / -1.1 | +0.7 / -1.7 | -0.9 / +0.8 | +0.0 / +0.0 |
| arms5 | -33 | +11.8 / +4.5 | +0.2 / -0.2 | -0.7 / -0.7 | -0.7 / -2.0 |
| arms6 | -42 | +5.1 / +2.5 | -0.7 / +2.7 | +9.5 / +10.1 | +11.8 / +11.0 |
| async | -601 | -1.3 / -1.8 | +1.6 / -4.5 | +6.0 / +4.5 | +4.7 / +7.1 |
| first | -42 | +17.8 / +14.7 | +3.2 / -8.4 | +16.5 / +67.7 | +20.6 / +18.5 |
| held | -70 | -15.3 / -5.9 | +5.6 / +0.0 | +14.0 / +0.0 | +0.0 / +0.0 |
| last | -42 | +3.3 / -1.3 | +1.1 / -10.8 | -2.7 / +4.0 | +57.0 / +4.4 |
| pgo | -70 | -13.9 / -13.8 | +2.5 / -2.7 | +3.3 / -1.6 | +6.4 / +0.0 |
| scalar | 0 | +0.0 / +0.3 | -1.1 / +2.2 | -3.6 / +0.0 | +12.3 / +0.0 |

The six-arm table reduces bytes but regresses Chromium in both orders.
A frequent first arm favors a short comparison path. The 12.3% scalar
Worker swing on identical bytes cautions against interpreting single
runs. The real log analyzer shrank from 50,632 to 50,506 bytes. Native
CLI medians including startup were 4.89 → 4.95 ms on Wasmi and
44.52 → 43.69 ms on Wasmtime. Those results do not justify a new threshold.

Profile training took 8.47 ms median with 16,128 KiB median peak RSS.
The held-out result confirms a Wasmi gain for this one function and
no repeatable portable gain. Keep PGO and the existing automatic planner
opt-in. No release defaults or execution permissions changed.

To repeat the second order, create a fresh directory with copies of
each `NAME.before.wasm` named `NAME.after.wasm` and vice versa. Point
both execution harnesses to it without retraining or rebuilding. Reverse
the labels when computing the ratio. Keep both byte hashes per case.
