# Memobits remediation and verification record

The baseline is `27dd83e1` on local main. The tracked tree was clean.
No user workspace was removed. After `cargo clean` reclaimed 23 GiB, 72 GiB
were available. Tests and builds run sequentially under one lock with at
least 40 GiB free. This record follows the [verification contract](verification.md)
and [compatibility contract](../compatibility.md). No ABI, language or default
optimization change is assumed. A failed check requires investigation.
Missing hardware or matching failures do not constitute success.

## R0 · Reference and controls

Linux x86-64, four logical AMD Ryzen 9 9950X CPUs, Rust 1.99.0
(`b940084d7`), Cargo 1.99.0, Python 3.12.3, Node 20.20.2. Wasmi 2.0.0
and Wasmtime 38.0.4 use the locked dependencies. CLI defaults use
10,000,000,000 fuel and a 1 MiB guest stack unless overridden by a
fixture. Heap policy follows the individual manifests. Host authority
comes from explicit grants. The portable event examples require compatible
scalar imports, unlike an import-free freestanding Core program.

Inputs are the Git tree of the named revision. SHA-256 of Cargo.lock
is `cb4045e4c55269054adff8023e4d8de419a6d79b4f3908dd9fc548474e51bd60`.
At R0 the digest of the sorted example inventory is
`91e8166352c7c7303b7aaaa66d12d2c84dbc8debf706f18e2af75eaa8e7be633`.

```sh
git ls-files -z examples | sort -z | xargs -0 sha256sum | sha256sum
export CARGO_PROFILE_TEST_DEBUG=0 CARGO_PROFILE_DEV_DEBUG=0
export CARGO_INCREMENTAL=0 CARGO_BUILD_JOBS=3
python3 -B .github/scripts/test_ci_scope.py
FORCE_COMPILER=true GITHUB_OUTPUT=/dev/null python3 -B .github/scripts/ci_scope.py
cargo fmt --all -- --check
cargo check --locked --workspace
cargo clippy --locked --workspace --all-targets -- -D warnings
cargo test --locked --workspace --no-fail-fast
cargo test --locked -p memobits-cli --test fixed_memory_packages extended_fixed_workloads -- --ignored --test-threads=1
cargo build --locked -p memobits-cli -p memobits-runner
bash .github/scripts/cli-smoke.sh debug default
cargo test --locked -p memobits-cli -p memobits-runner --no-default-features --no-fail-fast
cargo test --locked -p memobits-cli --no-default-features --test fixed_memory_packages extended_fixed_workloads -- --ignored --test-threads=1
cargo build --locked -p memobits-cli -p memobits-runner --no-default-features
bash .github/scripts/cli-smoke.sh debug light
cargo build --locked -p memobits-cli -p memobits-runner
```

Each phase uses the above local gate. Smoke checks run the guide from
source, standalone Core and both binaries. The default profile additionally
runs Core on Wasmtime and the Component. The light profile must reject
Components. The extended fixed workload runs separately in both profiles.

Use separate snapshots of `15e3d599`, `f5761c92` and `27dd83e1` at the
same build path. Save each binary before replacing its inputs.
Run [equivalence](tools/equivalence.sh) in an isolated source copy with
no pre-existing `target/equivalence-work`. Inspect individual exits, test
rebuilds and hashes. Check optimized Core separately. Browser tests use
Playwright headless Chromium on loopback, SwiftShader and synthetic media
where requested. This does not exercise physical devices.

```sh
cargo build --locked -p memobits-cli
cargo build --locked --release -p memobits-cli
MBBIN="$baseline" bash docs/compiler/tools/equivalence.sh "$out"
python3 benchmarks/optimizer/projects.py "$baseline" "$candidate"
cargo build --locked -p memobits-cli --bin mb -p memobits-runner --bin mb-runtime --example web_descriptor
web=crates/memobits-runner/web/platform
python3 "$web/build.py" "$web/example" "$work/site"
python3 "$web/build.py" "$web/probe" "$work/probe"
node "$web/verify.cjs" "$work/site" "$work/probe"
python3 crates/memobits-runner/platform/verify.py
```

The shell variables designate absolute paths for the saved CLIs and fresh
output locations. Browser commands need Playwright on Node's module path.

**R0 result.** Workspace 2,900 passed, light 1,607 passed. The single
ignored workload passed separately on both profiles. Guide 425 on each.
All 66 project checks, source runs, tests, builds, repeat comparisons
and artifact runs succeeded. The 132 hashes are the reference.
Single-file syntax passed on 66 projects. Standalone analysis and ownership
each succeeded on five and returned 1 on 61 due to missing project context
(including imports, Core names, generated types and embedded files).
These are recorded as negative controls, not successful checks. All 66
optimized Core binaries matched between `15e3d599` and `27dd83e1`.
The two later reference revisions produced identical CLI bytes within
each profile. Web platform and common native drivers passed on Chromium
161.0.8219.4 and supported native engines. Physical hardware remains unverified.

## R1 · Storage and notebook

The old notebook left a denied slot at "Loading..." and accepted 4,097
UTF-8 bytes. Chromium 161 page and Worker now report "Load failed" and
"Stored note exceeds 4096 bytes", keep failed slots disabled and preserve
the permitted 4,096-byte value across interrupted I/O. Only the allowed
keys were read. The [notebook test](../../crates/memobits-runner/web/platform/notebook.cjs)
and shell checks cover retry, deletion, storage reopen and teardown.
Run the two Web builds and verify command above followed by
`node "$web/shell.cjs" "$work/site"`.

The SQLite fixture returned success for 65,537 bytes before the fix.
`cargo test --locked -p memobits-runner --lib stored_chunk_read_bounds`
now checks up to 2 MiB, malformed rows and rollback with the store reopened.
The existing native size failure is 4 and the Web oversized read remains 3.
Both return empty payloads. No new grants.

With 8,193 numeric keys and 16,384 chunks the [IndexedDB probe](../../crates/memobits-runner/web/platform/storage-scale.cjs)
observed 24,577 keys in one result before the fix. Numeric pages now
contain at most 256 keys and zero chunks. Sparse grants required 33 pages.
The 4,097th allowed entry stops the read and cancellation stops further
pages. Chromium's coarse heap reading stayed at 10,000,000 bytes even in
the control. The key count is measured, a byte saving is unproven.

**R1 local gate.** Workspace 2901 passed, light 1608 passed.
Extended fixed workload and 425 guide tests passed on both profiles.
Formatting, workspace check, Clippy and documentation routing passed.

## R2 · Proof boundaries and edit replay

An injected pass changed a nested nominal definition under an unchanged ID
and reached the next pass in the baseline. The [manual driver](../../crates/memobits-compiler/src/passes.rs)
now shares the planner's full declaration comparison. This regression
injects a bad transformation. No existing production rewrite was observed
changing the layout.

The baseline also successfully built Wasm at `cache/memobits-v1.bodies`
while using that directory for the build cache. A pre-lookup check now
rejects overlapping output sets. The [cache tests](../../crates/memobits-cli/tests/cache_tests.rs)
include warm and cold paths, host and grant changes, corruption, foreign
compiler data and case aliases. The actual volume was Linux case-sensitive.
Neither checksums nor role separation make an untrusted cache safe.

The [editor protocols](../../benchmarks/optimizer/dependencies.md)
separate correctness, timing and the old mixed protocol. Replaying every
revision covers both directions, including the even indices missed by
the old probe. The fixtures compare diagnostics and warnings with fresh
analysis. No nonempty warning was produced by these inputs. Validation
keeps the global type, duplicate path and ownership gates. Alias,
fan-out, nested, cyclic, captured, changed and disappearing edges have
focused tests. Reproduce using the three commands in the protocol notes
and the local gate above.

On both release compiler libraries the updated probe replayed 36 revisions
per project and mode across three projects and three edit modes, including
the failed and repaired revision. All 648 comparisons succeeded. Timing
and historical runs each produced nine scenario groups. The initial
shared-target A/A run was excluded and the candidate compiler crate was
explicitly rebuilt before collecting the matched runs.

**R2 local gate.** Workspace 2909 passed, light 1611 passed.
Extended fixed workload and 425 guide tests passed on both profiles.
Formatting, workspace check, Clippy and documentation routing passed.

## R3 · Fresh compilation

[Paired driver](../../benchmarks/optimizer/paired.py), Linux CPU 2,
release, three excluded warmups per side, alternating order in two
independent series. Run from the repository root with absolute CLI paths.
The old compiler is `15e3d599`, the comparison is `f5761c92`. A clean
rebuild of the old source was byte-identical. The driver compares
artifacts and streams, checks decisions outside timing and runs synthetic
Core outputs. These measurements include GNU time and fresh process startup
with warm system caches. They do not measure guest execution.

```sh
python3 benchmarks/optimizer/paired.py "$OLD" "$NEW" --cpu 2 --mode auto --samples 31 --control "$REBUILT_OLD"
python3 benchmarks/optimizer/paired.py "$OLD" "$NEW" --cpu 2 --samples 10 --project bigint --project no-rule --project rewrite --run-core
```

Bigint also regressed in check (+7.1/+5.8%), plain Core (+4.9/+6.4%)
and Component (+6.2/+5.6%). In separate instrumented builds the ten
post-warmup Bigint trials had identical loan call and allocation counts
(74, 424309). Inclusive loan median grew from 33.86 to 37.51 ms, main
from 54.28 to 58.10 ms. The new baseline comparison ran zero times.
Each probe emitted the same bytes as its uninstrumented counterpart
on Bigint, Guide and Mini Games. Times overlap. Wrapped memcpy/memmove
counts exclude inlined copies.

Disassembly showed calls into tree iterators on empty provenance in
the new build. Restoring just the old ownership entry file in a disposable
build brought Bigint within 0.6% of the reference in both orders. Compiling
only that crate as a single codegen unit also removed the excess (15 samples
per order). Neither experiment changes the shipping build settings or
disables incremental checks.

The isolated empty-union guard recovered most of the loss. Bigint was
still 0.9/1.5% above the historical reference. Reversible loan replay
also removes an entire vector clone per instruction. Tests compare incoming
and outgoing states with cloned snapshots, check loan metadata and self-edge
delivery, and count cloned slots. Assignment and field exchange remain
covered by the CLI loan and record update suites.

Final wall median changes against `15e3d599` (31 samples per order,
old-first/new-first warmups, both orders alternate). CPU medians also fell
in all fourteen comparisons. Median peak RSS changes ranged from −0.83%
to zero. These are host compiler results.

| Project | Original regression | With replay |
|---|---:|---:|
| stock-ledger | +2.28% / +3.55% | -8.26% / -6.61% |
| event-replay | +2.76% / +0.85% | -9.62% / -9.98% |
| nbody | +7.51% / +5.97% | -21.00% / -20.65% |
| bigint | +5.61% / +5.24% | -15.22% / -14.21% |
| mini-games | +2.90% / +5.02% | -13.68% / -13.61% |
| xor-mlp | +3.63% / -0.12% | -9.02% / -8.57% |
| guide | +1.22% / +2.04% | -3.72% / -4.09% |

**R3 local gate.** Workspace 2910 passed, light 1611 passed.
Extended fixed workload and 425 guide tests passed on both profiles.
Formatting, workspace check, Clippy and documentation routing passed.
