# Acceptance runs and limits

## What was tested

The source baseline for this set of changes is `db64990f`, after the SDK
repair. Linux builds used Rust and Cargo 1.99.0 on x86-64, three Cargo
jobs and three test threads. The two release-profile tool archives used
for application checks were built at `97c63bca`. Each archive includes its
own Web SDK. The later changes to guest applications, tests, source
libraries, builders, documentation and inventory tooling are tested using
those tools. To reproduce, use the source tree containing this report.
Use a scratch directory and put the extracted default archive on PATH.

The [verification contract](../../compiler/verification.md) remains the
authority for compiler checks. Local runs included the following.

| Run | Result |
| --- | --- |
| Workspace default | 3,145 passed. Two explicit workload tests passed separately with a single test thread. |
| Editor timings | 70 passed. |
| CLI and runner light | 1,732 passed. The two explicit workload tests also passed under this profile. |
| Compiler CLI cases | 50 passed across portable packages, web builds, LSP and generic method selection. These overlap the workspace suite. |
| Package signatures | Generated Core inventory reproduced. The registry printer test reparsed a bounded generic declaration. |
| Guide | 440 passed. Source, Core on both engines and Component returned `Ok(i32(42))`. A compiled test artifact also passed all 440. |
| Package tests | Portable 99, Unicode 4, mb-http 5 and mb-game 11 passed. |
| Unicode | 1,391 grapheme spans, 400,680 normalization assertions for each of two API families, 12,156 case checks and one-page refusal and recovery passed. |
| Examples and host checks | 68 example project rows plus V3 and ownership checks. The host matrix completed 57 commands with no failures. |
| Browser application checks | See [application evidence](README.md#application-matrix) and [game measurements](games.md). Real automated Chromium on Linux, SwiftShader for WebGL and emulated touch. |
| Compatibility | Default 30 checks, light 22, no skips in the two-package rehearsal. Upgrade and rollback each exercised 14 default or 11 light checks. Previous and current guides contain 436 and 440 tests. |

Numbers from overlapping suites are reported separately. The installed
browser smoke also runs a single-build compatibility probe, which cannot by
itself verify cross-version behavior. The separate two-package rehearsal
used the earlier binaries, SDK and guide from `db64990f` in both directions.
The light build refuses Wasmtime and Component execution. The stock input
set includes valid, zero, short, unknown, absent and denied cases. The two
native engines in the default profile and the browser page and Worker
agreed on results for the same guest bytes.

## Commands

Run the heavy steps sequentially. Preserve the previous and current
directories separately. Set `old` and `current` to parent directories
containing the extracted `default/` and `light/` tool archives, and
`previous_guide` to the previous revision's guide directory. Set `ucd`
to the [pinned Unicode inputs](../../../crates/memobits-core/unicode/README.md).
The browser suites require Playwright and Chromium on this machine.

```sh
cargo fmt --all -- --check
cargo check --locked --workspace
cargo clippy --locked --workspace --all-targets -- -D warnings
cargo test --locked -p memobits-cli --features editor-timings --bin mb
cargo test --locked --workspace --no-fail-fast
cargo test --locked -p memobits-cli -p memobits-runner --no-default-features --no-fail-fast
cargo test --locked -p memobits-resolve --example core_inventory
cargo build --locked -p memobits-resolve --example core_inventory
python3 docs/development/maturity/generate_core_inventory.py --check
python3 benchmarks/maturity/public_docs.py --check \
  --mb "$current/default/mb" --core-inventory target/debug/examples/core_inventory
python3 crates/memobits-core/unicode/verify.py "$ucd" "$current/default/mb"
python3 crates/memobits-core/unicode/verify_low_memory.py "$current/default/mb"
for profile in default light; do
  python3 benchmarks/development/verify/run.py --bin "$current/$profile" \
    --mode "$profile" --browser --compat --previous-bin "$old/$profile" \
    --previous-guide "$previous_guide"
done
```

For the two normally ignored workloads, use `MEMOBITS_SCALAR_PAIR` pointing
to a fresh directory with `before.wasm` and `after.wasm` built by the
respective trusted tools from `benchmarks/development/ring-reserve/project.toml`
with `--core --strip --optimize`. Run the following, then repeat with
`--no-default-features` before the test-runner separator.

```sh
cargo test --locked -p memobits-cli --test alloc_layer --test fixed_memory_packages \
  -- --ignored --test-threads=1
```

CLI smoke checks used the matching debug profile after each build. The
[examples runner](../../../.github/scripts/example-ci.py), [V3 matrix](../../compiler/tools/v3-matrix.sh),
[owner matrix](../../compiler/tools/owner-matrix.sh) and [host matrix](../../compiler/tools/host-matrix.sh)
have environment-specific prerequisites. The [public documentation checker](../../../benchmarks/maturity/public-docs.md)
checks signatures, CLI help, a fresh Web starter and the game README
example. That example returns 26 on source and the same Core file in both
native engines. The [application index](../../../examples/README.md#host-examples)
links the individual client, browser, SQLite and streaming procedures.

## Independent reproduction

Two fresh agent sessions received extracted tools, the relevant library,
consumer and documentation in separate directories. The tests ran outside
the source checkout. These are automated onboarding checks. Neither was a
human usability test.

- The HTTP session changed the catalog heading to “Neighborhood events”.
  The staged guest was 153,669 bytes. Its visible heading was verified over
  HTTP 200. Five library tests and the native integration suite passed,
  including rollback, reopening and graceful shutdown.
- The game session changed just the trial market's deadline and matching
  boundary test from 3,600 to 4,500 ticks. All four application tests
  passed, the source replay returned 42 and the site exported eight
  session functions. Chromium showed 75 seconds and passed the keyboard
  victory, save, restart and restore checks. The shipped game retains its
  60-second deadline. Neither trial edit is included in this repository.

Independent reviewers compared compiler, Core, host, application and
documentation changes. The [decision ledger](issues.md) records reproduced
issues and follow-up tests. The first integrated workspace run surfaced
a stale Unicode suite count and a transient Linux error when launching a
fresh copy of the compiler. Both were fixed and the complete suite was
repeated. Static checks alone cannot verify arbitrary shell snippets,
every possible public type combination or third-party host behavior.

The native services are loopback samples with bounded network and storage
policies. Physical devices, hardware GPU performance, other browsers,
public network deployment, authentication and transport encryption were
outside these application trials. Operating-system CI jobs and these Linux
application runs have distinct coverage. No stable ABI or release is declared.
