# Reproduce the A2 comparison

Use Linux, Python 3.11+, GNU time, the [numeric dependencies](../../../docs/development/numerics.md#reproduce-the-checks)
and the [A0 browser pin](scope.md). Use both default release installations.
Run from the candidate source root. Keep a clean reference checkout in
`BASE`. Set absolute paths for `BEFORE_MB`, `AFTER_MB`, `BASE` and
`SEED`. The last is a Cargo target directory containing a release build.
Keep the two tool paths separate from all temporary builds.

```sh
export MBBIN="$AFTER_MB"
for driver in applications app_accuracy; do
    python3 -B "benchmarks/development/numerics/$driver.py" \
        --before-root "$BASE" --before-bin "$BEFORE_MB" > "$driver.json" || exit 1
done
python3 -B benchmarks/development/alpha/stages.py --help
```

The help text of [stages.py](stages.py) contains the complete preparation,
build and comparison commands. It injects timers into two disposable source
trees. Each gets a private target, seeded with third-party dependencies.
Remove the workspace packages from each seed before compiling. Run only
one build or timing group at once. The source hash covers each copied
file's path and contents before instrumentation. A second hash covers the
driver. Keep the source snapshots unchanged until comparison completes.
Check the recorded revisions, input status and application hashes.

For each compiler the source run checks the frozen example README output
and amortizes nothing across invocations. For each process it records
nanoseconds in package loading, compilation, engine preparation and the
entry call. The last includes lazy work and host callbacks.
`startup` is the sum of `bundle`, `root_compile`, `link`, `instantiate` and
`lookup` in each sample. Do not add medians of individual stages. The
source path and published module include different metadata, so keep their
hashes separate. Ordinary artifact runs use one candidate runtime for both
writers and include launch, loading and teardown. A separate browser
measurement times the entry on a new instance of an already compiled
module. Compare only like-for-like intervals.

## Short Worker calls

Use the same binaries as the ordinary application comparison. Verify
the printed hashes against the Core hashes in `applications.json`. This
probe runs both compilation orders, on the page and in a Worker. One mode
makes one call per fresh instance. The other amortizes the clock read over
64 checked calls on the same instance, then starts over with a new instance.
Each uses 20 warmups and 200 alternating pairs. Both modes exclude
instantiation and check the result of every call. The 64-call trial also
checks that the fixed heap can be reused for that many calls.

```sh
dir=$(mktemp -d)
mkdir "$dir/before" "$dir/after"
project=examples/apps/stream-report/project.toml
"$BEFORE_MB" build --project "$project" --core --output "$dir/before/stream-report.wasm"
"$AFTER_MB" build --project "$project" --core --output "$dir/after/stream-report.wasm"
node benchmarks/development/numerics/app_browser.cjs --stream-samples \
    "$dir/before" "$dir/after" > stream-focus.json
```

For the optional local fixtures use the [guest pair driver](../../../docs/development/guest-performance.md#measurements).
Record both starting orders and retain the raw samples. Compare RSS of
the whole process separately from declared or observed guest pages.
Remove only the disposable directories created for the measurement.
