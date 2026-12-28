# Editing the inventory and existing applications

The [editor](../../crates/memobits-cli/src/lsp.rs) keeps declaration names,
kinds and byte spans with a document revision. A cancelled scan cannot
publish a partial index. Requests derive aliases and client URIs from their
own snapshots. Closed files are reread, and only identical bytes keep the
index. Closed documents do not retain token streams from this scan.
The retained index scales with declarations in the current inventory.
In-flight requests can temporarily hold older documents.

The resolver collects parser errors and warnings before resource expansion.
With both lists empty, an open buffer whose path and bytes match a loaded
module already has a known empty syntax list. Other buffers use the original
parser. Navigation can still request a token tree lazily. A root with no
dependencies needs no external source build directory. The ordinary graph
loader still checks it. Roots with dependencies keep the full preparation
path. No edits carry proofs across changed source locations.

## Replay

Build the reference from 69c04d41 and the candidate separately with
`cargo build --locked --release -p memobits-cli --features editor-timings`.
Save each mb executable before replacing it. Run from the candidate root
with absolute paths in OLD and NEW. Linux provides the process memory data.

```sh
python3 docs/compiler/tools/editor_projects.py "$OLD" "$NEW" \
  crates/memobits-runner/platform/inventory crates/memobits-runner/platform/stock-ui \
  examples/apps/event-replay examples/apps/stock-ledger examples/guide
python3 docs/compiler/tools/editor_profile.py "$NEW"
cargo build --locked --release -p memobits-cli
cargo build --locked --release -p memobits-compiler --example edit_matrix
work=$(mktemp -d)
python3 benchmarks/optimizer/edit_matrix.py "$work/edits" --live target/release/examples/edit_matrix \
  --disk target/release/mb --sizes 10 100 --repeat 15
```

The [project replay](../compiler/tools/editor_projects.py) stages the two
Web guests with their SDK or copies a self-contained source project.
It requires an initially clean main file. It changes an appended helper,
checks four concurrent definitions after every fifth edit, shifts the
whole file, breaks syntax and repairs it. Compare publication and definition
responses in both process orders. Three warmups precede 60 steady edits and
12 navigation bursts. The separate [edit matrix](../../benchmarks/optimizer/edit_matrix.py)
uses fresh checked IR and ordered diagnostics as an oracle, including fanout,
generated functions and resource replacement. CLI LSP tests cover removed
dependencies and external edits.

## Linux x86-64 release observations

Each cell gives the two process medians in execution order within a side.
Times are milliseconds. The memory column gives the larger final resident
set in KiB. These observations are specific to this machine.

| Project | Publication before → after | Four definitions before → after | RSS before → after |
| --- | --- | --- | --- |
| Inventory | 3.86/3.82 → 3.63/4.47 | 5.90/6.21 → 2.60/3.09 | 25016 → 26016 |
| Stock UI | 4.51/4.16 → 4.42/3.80 | 7.26/6.56 → 3.54/2.97 | 26240 → 28384 |
| Event Replay | 1.79/1.87 → 1.58/1.57 | 0.71/0.83 → 0.92/0.83 | 16744 → 17548 |
| Stock Ledger | 1.98/1.84 → 1.58/1.52 | 0.85/0.80 → 0.95/0.90 | 16724 → 18176 |
| Guide | 4.32/4.30 → 3.66/4.55 | 36.41/91.76 → 13.03/23.48 | 26584 → 36440 |

An initial experiment deferred token work without indexing declarations.
It shifted cost to navigation, including a 0.84 → 1.18 ms Event Replay
burst. Keeping the index improves both Web navigation workloads and the
guide. Small projects can still pay a few tenths of a millisecond on first
navigation. Peak guide RSS was 44,224 → 42,812 KiB despite higher end RSS.
Inventory publication p95 ranged 4.47–4.57 → 4.26–7.26 ms. Stock UI
navigation p95 ranged 8.53–9.20 → 4.51–5.32 ms. Guide publication p95
varied widely, including 27.51 ms in a reference run. No general tail or
memory improvement is claimed.

Set `MEMOBITS_EDITOR_TIMINGS=1` only on a timing build to see queue,
parser, publication and per-root reuse records on stderr. A full-path
record means no exact semantic, local or body shortcut. Some checked
bodies can still be reused on that path. In these steady edits the
candidate took no full paths, saved one parser invocation per edit and
had median queue waits of 9–15 microseconds. The dominant cost remains
semantic processing, graph loading and workspace refresh together.

## When to use the build cache

With `--cache-dir`, an exact artifact avoids code generation. Current
builds also report [syntax reuse](syntax-reuse.md), separately from
checked bodies and encoded bodies. The following break-even estimates
describe the earlier compiler without persistent syntax. Add
`--optimize --explain-optimizations` to see function/rule evidence and
which proofs were rechecked. Disk records cannot supply verification.

The matrix measures fresh processes with file writes. Approximate the
break-even fraction of unchanged invocations by dividing the edit penalty
by the difference between changed and exact cache medians. This ignores
the initial fill, mixed-workload variance and eviction. With 100 functions,
a late edit took 7.33 ms uncached, 7.82 ms cached and 4.97 ms on an exact
hit, implying about 17% unchanged. Replacing all bodies raised the
threshold to 39% (7.10, 8.46, 4.99 ms). A 10-function late edit needed
about 43% (3.98, 4.37, 3.48 ms). Keep the cache private and opt-in.
