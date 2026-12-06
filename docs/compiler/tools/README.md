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
its output, so inspect those results as well as the directory diff.

The one-off spelling migration scripts (`migrate_types.py`, `migrate_alloc_list.py`) were removed; the old spellings are compile errors now. They remain in git history (commit `7e4a3f9`).
