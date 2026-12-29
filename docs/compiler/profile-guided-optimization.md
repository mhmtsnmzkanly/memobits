# Profile-guided and incremental optimization

Both features build on the [bounded planner](optimization-planner.md).
Profiling is optional. An ordinary build neither executes the program nor
consults a profile. No source language rule changes are required.

## Train and build

Use an existing writable directory. The training command executes the
application once and creates a **new** profile file. Pick a new path for
each training run. The following commands use a shell temporary directory
and the [event replay application](../../examples/apps/event-replay/README.md).

```sh
work=$(mktemp -d)
project=examples/apps/event-replay/project.toml
mb build --project "$project" --profile-generate "$work/run.mbprof"
mb build --project "$project" --core --optimize --profile-use "$work/run.mbprof" --cache-dir "$work/cache" --explain-optimizations --output "$work/run.wasm"
mb run "$work/run.wasm"
mb build --project "$project" --optimize --profile-use "$work/run.mbprof" --output "$work/run.component.wasm"
mb run "$work/run.component.wasm"
```

Both executions return `Result: i32(42)` with the default CLI. Component
execution requires the Wasmtime feature. The same profile works for both
outputs because the input program is identical. Training writes only the
profile. It excludes manual passes, optimization flags, output selection
by path, stripping, `--split-debug`, `--function-names` and the build cache.
Profile use requires `--optimize`.
Library, session, test and binary dependency builds cannot train or use
profiles.

## What is measured

The [encoder](../../crates/memobits-wasm/src/module_encode.rs) instruments
each reachable guest function entry with an i64 global increment in a
private training module. The exported counter names refer to IR function
IDs, even when adapters, indirect calls or dead code change Wasm indices.
Counters precede the worklist globals for recursive cleanup. Their count
is known before code emission, while cleanup kinds can be discovered as
late as the drain function. The collector assigns zero to functions without
an emitted counter. A loop
within one invocation counts as one entry. Recursion counts every call.
Only the temporary module has the extra globals. It never enters the body
cache or the published Core or Component.

The [collector](../../crates/memobits-cli/src/training.rs) instantiates
fresh compiler output in Wasmi. It rejects all imports and supplies no
host capabilities, including console, argument, file or browser services.
The limit is 1,000,000,000 fuel units including instrumentation and 64 MiB
of linear memory. These bounds do not cap compiler memory or wall time.
An instantiation failure, trap or fuel exhaustion prevents publication.
A normal return, including a guest `Err`, is a completed execution.
Training does not check that the input exercise is representative.

The CLI accepts at most 250,000 function counts. The private format has a
version, a source and compiler revision fingerprint, little-endian u64
counts in IR order and a SHA-256 checksum. The key covers resolved source
paths and contents, expanded embedded resources, project configuration
and compiler build identity. After an edit, regenerate the profile or
omit `--profile-use`. An ordinary cache hit cannot bypass profile checks.
The checksum detects corruption and does not authenticate a producer.
Use locally generated profiles. Profile counts never provide safety proofs.

## Inspect recorded calls

`mb build --profile-report PATH` validates a local training profile against
the same application revision, then prints a JSON object with a `functions`
array. It does not execute the guest or publish a build. Each row includes
the function's IR index, canonical package, module segments, name, source ID,
start and end byte offsets, and the exact unsigned decimal string `calls`.
Rows are ordered by descending count, with ties in IR order. Use the same
project path and host selection as for training. A stale or damaged profile
is an error. This report measures function entries only. It supplies no
instruction timings, breakpoints or allocation samples.

## How decisions change

For the seven local rules and whole-program pruning, multiply each
function's estimated saved operations and extra operations by its entry
count capped at 64. Pruning credits execution savings only for a proven
branch and dead definitions in reachable blocks. Unreachable calls and
definitions can still earn byte savings. The profile leaves the size
estimate and whole-program verification charge unchanged.
Without a profile the multiplier is one. Cold functions can still earn
size credit. A rule is selected across the program, so a hot function can
justify rewriting cold sites too. Inlining keeps its static cycle model
and the first 32 eligible sites in program order. Entry counts cannot
identify the hot call site of a callee with multiple callers. There are
no branch histograms, input merging, timing feedback or per-engine weights.

## Reuse after an edit

Run `mb build --optimize --cache-dir DIR --explain-optimizations` before
and after editing a function. The
[optimizer cache](../../crates/memobits-compiler/src/passes/planner/incremental.rs)
is independent of training. Use a private trusted directory. Anyone with
write access to the build cache can supply executable artifacts.

- Exact hits include profile content in the artifact key and skip planning.
  An edit can still reuse the pre-pass semantic snapshot and final Wasm bodies.
- A local entry groups up to seven rule results under one fingerprint of the
  current function, including its signature, spans, slot and type table.
  Counts include negative results. The hit metric counts function-rule
  pairs. It is separate from the number of Wasm bodies reused.
- Matching List and String sites retain block and instruction indices.
  Recheck the operand and loan pattern before replacing each query.
  Other local transformations recollect positive sites on the affected
  functions. Profile weights, global costs and pass order are recomputed.
- A changed function gets a new fingerprint before another lookup.
  Inlining inspects current callees. Pruning recomputes transitive
  dependencies on the current program because an unchanged caller can
  acquire a new effect through an edited callee. Applying either rule
  invalidates all current lookup slots. All modified revisions must pass structural,
  dominance, ownership and declaration checks before emission. Only the
  [in-memory verifier](optimization-planner.md#verification-between-passes)
  can reuse those checks within a pass pipeline.
- Unused entries retire on completion. The plan payload has an 8 MiB
  limit within the existing 64 MiB trusted file. Incompatible generations
  and damaged records fall back to recomputation. The 250,000 IR-unit
  planner gate still applies separately.

See [release measurements](../../benchmarks/optimizer/pgo.md) for the
cost of training, editing and exact hits. The [CLI regressions](../../crates/memobits-cli/tests/profile.rs)
cover stale and damaged profiles, output overlap, callee edits, damaged
plan records and execution parity.
