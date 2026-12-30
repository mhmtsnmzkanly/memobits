# Development and verification

| Task | Reference |
| --- | --- |
| Build, inspect and profile | [CLI](../../crates/memobits-cli/README.md), [inspection](inspection.md), [performance](../compiler/refactor/README.md) |
| Diagnose an edit | [Cache and incremental checks](syntax-reuse.md), [editor](editor.md), [dependency diagnostics](editor-checks.md) |
| Verify behavior | [Ownership](owners.md), [view and task regressions](language-checks.md), [numeric checks](numerics.md), [Wasm size](size.md) |
| Run applications | [Core](core.md), [hosts](hosts.md), [offline inventory](application.md), [tasks](tasks.md), [bounded import](data.md), [games and services](maturity/README.md) |
| Review a release | [Current gates](readiness.md), [compatibility](../compatibility.md), [alpha trial](alpha.md), [beta](beta.md) |

## Reproduce the local gates

Use the commands in [the verification contract](../compiler/verification.md) for formatting,
strict Clippy, workspace tests, both native profiles, extended fixed
workloads and smoke tests. Run the installation runner for each profile
before replacing the binaries. The [host matrix](../compiler/tools/host-matrix.sh)
needs the default CLI, runtime and web_descriptor, Playwright, Chromium,
Node, Xvfb and a new absolute output directory. Run it with the original
Cargo target directory or extract the full default distribution and add
the matching `examples/web_descriptor` test helper there. An isolated
copy of `mb` requires its own `share/memobits/web` for the builder test.
The CLI only uses the checkout SDK from its original Cargo target
directory. Keep the source tree and private policies outside the served
directory. Additional commands run
from the repository root with a fresh working directory.

```sh
work=$(mktemp -d)
cargo build --locked -p memobits-cli --bin mb -p memobits-runner --bin mb-runtime --example web_descriptor
cargo clippy --locked -p memobits-cli --features editor-timings --bin mb -- -D warnings
python3 -B benchmarks/development/verify/run.py --mode default --bin target/debug --compat --browser
python3 -B crates/memobits-runner/platform/typed-check.py
python3 -B crates/memobits-runner/platform/stock-ui/check.py
bash docs/compiler/tools/host-matrix.sh "$PWD" target/debug "$work/hosts"
target/debug/mb build --lib --core --session --project benchmarks/async-session/project.toml --output "$work/task.wasm"
node benchmarks/async-session/browser.cjs "$work/task.wasm"
node benchmarks/async-session/deadline.cjs "$work/task.wasm" "$PWD/target/debug/mb"
```

Run one heavy command at a time with at least 40 GiB free. Keep results
and private policies outside version control. Linux measurements do not
cover Windows x86-64, macOS ARM64, physical peripherals or other browsers.
A release still requires testing on the target systems and owner approval.

## Upgrade and fallback

Retain the old installation and complete artifact sets. Build to new
directories. Pair each Wasm file with its own JSON locator, WIT where
applicable and external dependency directory. Verify both reader directions
before switching. On failure restore the entire previous directory. Rebuild
private caches and regenerate profiles per compiler. The package and entry
metadata stay at v12, artifact header, locator and lock at v2, bundle and
native provider at v1, and the component host at `memobits:host@1.0.0`.

Keep the raw SDK available for small deployments. Deploy the new Web shell
and guest together for status announcements and button locking. Rebuild
both together on rollback. The sample uses a new versioned storage
namespace. No automatic migration, synchronization across tabs or arbitrary
offline write queue is provided. The borrowed event body cannot outlive a
turn. Persistent guest owners remain confined to trusted state sessions.
No new general host permissions or JavaScript execution facility are added.

## Decisions still reserved

ABI stability, persistent guest state in interactive events, expanded
authority, package distribution, automatic optimization and mandatory
collection substitution all require separate decisions. Evidence here
supports application-local adapters, optional storage strategies and
explicit compiler flags. It does not authorize wider defaults.

## Local acceptance record

Linux x86-64, stable Rust, single Cargo queue, no incremental Rust builds.
At `07eef56c` the workspace passed 2,935 tests. The CLI and runner with
default features disabled passed 1,630. The ignored extended fixed-heap
workload passed separately on both profiles. Both installation checks
reported 425 guide tests. The default check completed 28 groups, the light
check 15, including the expected Component refusal. The sole subsequent
Rust change at `b90f02ec` scopes mutability in a test to the Wasmtime
configuration. All three custom host tests passed again in each profile,
and formatting and strict workspace Clippy passed again.

Chromium 161.0.8219.4 and native hosts completed the 57-command matrix.
Hardware checks used simulated devices, virtual credentials, software
graphics and a virtual display where needed. The portable inventory ran
six input and grant cases on Wasmi, Wasmtime, page and Worker from the
same bytes. SHA-256 digests for this run follow.

| Fixture | SHA-256 |
| --- | --- |
| Portable stock | `22ccfbb16a5131eb934f5325784a61f566264af6575ddf013d18a9ab9f6cb0c1` |
| Stock UI | `4f963455bfa7bfcb447b79698d78e06d9967a6419451806d14925fba3557479b` |
| Trusted task session | `7515321124144dd214b0c83839d9b23cd8404b24be4397688e27955423d9e2db` |

The cross-build rehearsal at `b90f02ec` paired a saved pre-change debug
installation with the new release-profile installation. Both directions
passed ten groups each, including Component recovery and four package
linkage modes. This is a local upgrade exercise, not a published release
compatibility promise. The [optimized corpus](../../benchmarks/optimizer/projects.py)
produced byte-identical optimized Core for all 66 compared projects
against the release baseline. No runtime speedup follows from equal bytes.

The [release comparisons](../../benchmarks/development/dispatch/README.md#linux-x86-64-results-at-b90f02ec)
isolate dense dispatch from the other rewrites and measure held-out
function arguments. The shortcut saved bytes but slowed six-arm browser
dispatch. The same-program profile helped Wasmi on one held-out function.
Neither experiment warrants a change to compiler defaults.
