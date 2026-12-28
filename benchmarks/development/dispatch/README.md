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
