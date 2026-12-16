# Development tools

Helper scripts used while developing the compiler. They are not part of the
`mb` tool and are not run by the test suite.

| Script | Purpose |
| --- | --- |
| `equivalence.sh` | Captures the output of `mb check/run/test/build`, standalone Wasm runs and `syntax/analyze/ownership` for every example project, plus Wasm hashes. Run it with two compiler builds (`MBBIN=<other mb>`) and `diff -r -x build.log` the outputs to prove a change is behavior-preserving. |
| `fmt-snapshot.sh` | Records check/test/run output of every example and analysis input; used to show `mb fmt` changed no behavior. |

Run the snapshot tools from the repository root. For example:

```sh
cargo build -j1 -p memobits-cli
docs/compiler/tools/fmt-snapshot.sh /tmp/memobits-fmt-snapshot
MBBIN="$PWD/target/debug/mb" docs/compiler/tools/equivalence.sh /tmp/memobits-equivalence
```

`equivalence.sh` removes and recreates `target/equivalence-work` during its
run; do not store files there. It records individual command exit statuses in
its output, so inspect those results as well as the directory diff. Standalone
Wasm runs use the artifact header. Runs and tests grant the requested console capability with `--allow console`.

`wasm.sha256` records both normal (`*.wasm`) and test (`*.tests.wasm`) builds.
Each `mb build --tests` runs twice in separate processes. For each example,
check `*.buildtests.exit` and `*.rebuildtests.exit` for build failures.
`*.comparetests.exit` records the byte comparison (`0` for identical builds,
`1` for different bytes, greater than `1` for an error such as a missing file).
`test-build-failures.txt` lists each failed test build or comparison with
its project, step and exit code. Check that it is empty even if the two
snapshots are identical.

The one-off spelling migration scripts (`migrate_types.py`, `migrate_alloc_list.py`) were removed; the old spellings are compile errors now. They remain in git history (commit `7e4a3f9`).

## Architecture review

Run `python3 -B docs/compiler/tools/review.py 4db2049 HEAD` from the repository
root with Python 3.11 or newer. It reads committed trees without switching
branches and prints JSON. Counts include comments, blank lines and inline
tests under `crates/*/src`. The graph counts direct path entries in each
crate's ordinary dependencies, including optional entries. Use Cargo's
resolved tree to inspect active features and transitive dependencies.

The [measurement contract](../verification.md#repeated-map-measurements)
describes the separate execution benchmark.

## Map comparison

Run `python3 -B docs/compiler/tools/compare_maps.py target/debug/mb` from
the repository root after building the CLI. The script creates a temporary
project and compares EqMap with the LRU application's chained table for
5, 8, 64 and 256 keys. It checks the hit count and prints stripped Wasm
bytes, five wall times and their median in milliseconds after one warmup.
Each sample includes starting the CLI. Use a release binary for performance
decisions. See the [workload limits](../research.md#collections).
