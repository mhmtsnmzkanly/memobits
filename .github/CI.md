# GitHub Actions CI

CI uses standard GitHub-hosted runners with read-only repository content
permission and non-persistent checkout credentials. Rust stable and Cargo.lock
are used consistently. Cache keys distinguish the target and CI tier.

| Tier | Trigger | Coverage |
| --- | --- | --- |
| Fast CI | Non-main branch pushes, fork PRs, manual | Linux; route changes, check Markdown, quick compiler checks and/or selected examples |
| Full CI | Ready PRs to main, pushes to main, manual | Linux x64, Windows x64, macOS ARM64; route changes, full existing compiler matrix or selected examples |
| Release CI | v* tags, manual | Full reusable CI, optimized default and light builds, smoke tests and extracted toolchain checks on all three platforms, plus the Linux default Chromium check on tags and by default on manual runs |

## Release bundles

The `mb-<target>` Actions artifact keeps the standalone files under
`default/` and `light/`. For a complete installation, extract the matching
inner `mb-<target>-<profile>.zip` into a new directory. Keep
`share/memobits/web/` beside the binaries. Use an extractor that preserves
the executable bits on Unix, or run `chmod +x mb mb-runtime` in that directory.
The sibling `.zip.sha256` file checks the ZIP contents for accidental
corruption. This workflow does not sign binaries or publish a GitHub release.

The [package check](scripts/package-tools.py) unpacks each ZIP in a fresh
temporary directory, checks the tool pair's JSON version reports against the
expected target, revision and profile, and runs the [frozen source and CLI
checks](../benchmarks/development/contracts/README.md) against the extracted
executables. These cover both success and failure, including ownership,
manual permission grants and refusal of unsupported engines. A separate
[inspection](../docs/development/inspection.md) fixture steps and resumes
at a breakpoint, checks profile totals, distinguishes an unvisited branch
from an entry outside the test build and checks for accidental output.
The package check also verifies
the SDK, library starter, CLI starter test and its Core artifact. The extracted pair
checks a local lock before an edit, after the edit and after restoring the
source. It attributes the starter profile to its entry function. The ZIP
includes the task group and all three session modules. The Web notebook checks
include an import-free test, its coverage from the parent directory,
a byte comparison between the direct and
packaged Core builds and a descriptor digest comparison. This check does not
run a browser.

From the repository root with Python 3.12 and the matching pair already
built, package into a fresh output directory. Use `--profile light` for
an interpreter-only pair. Release CI supplies `MEMOBITS_REVISION` during
both Cargo builds and passes `--target` and `--revision` to the check.

```sh
python3 -B .github/scripts/package-tools.py --bin target/release --profile default --output target/bundles
```

### Chromium release check

The [Linux browser check](scripts/release-browser.sh) runs after packaging
the default ZIP. Tag runs require it. Manual runs can turn off the
`browser` input. A skipped check provides no browser evidence. The check
verifies the ZIP checksum and builds Notebook with the extracted SDK.
The [preview check](scripts/preview-notebook.cjs) saves and reloads a UTF-8 note through `mb serve`. The [shell test](../crates/memobits-runner/web/platform/shell.cjs) checks
installability, redirect denial, UTF-8 limits, persistence, failed writes
and mobile layout in Chromium. The [task group probe](../benchmarks/async-session/group.cjs) drives
the extracted SDK in a page and dedicated Workers, including a stalled
guest and its independently completing sibling. The [installation runner](../benchmarks/development/verify/README.md)
then builds Inventory with the same SDK, compares its Core Wasm digest and
results on Wasmi, Wasmtime, Chromium page and Worker, and exercises local
rollback. The browser fixtures use loopback. Cross-release upgrades and
physical devices remain separate checks.

To repeat locally on Linux, use Node 22, Playwright 1.66.1 with its
Chromium Headless Shell, Python 3.12, Bash, unzip and sha256sum. Make
Playwright available to Node through `NODE_PATH`. Run from the repository
root after the packaging command above.

```sh
bash .github/scripts/release-browser.sh target/bundles/mb-x86_64-unknown-linux-gnu-default.zip
```

### Host examples and local libraries

On Linux, Full CI runs the [CLI checks](scripts/host-cli.sh) after the
default build. They run tests for both [source libraries](../examples/libraries/README.md),
all four games, the stock model and the streaming importer. They also
stage and check all three HTTP applications with the platform adapter.
Run them from the repository root with Python 3.11 or later.

```sh
bash .github/scripts/host-cli.sh target/debug
```

The Linux Release Chromium step repeats these checks with the extracted
default SDK and runs the [host suite](scripts/host-examples.sh). It verifies
synthetic CSV, JSON and binary input, loopback submission and rejection,
and parser parity with Chromium and a Worker. The parser probe uses the
checkout's browser test harness. The services run with private SQLite
databases on loopback, including browser sessions for Board and Catalog.
The [game suite](../examples/libraries/mb-game/tests/README.md) checks four
replays across Wasmi, Wasmtime, Chromium and a Worker, exercises three
interactive sites and checks saved state reopening for all four games.
Colony's interactive victory route remains a separate test.

To repeat just this suite with the browser prerequisites above, pass the
directory containing the extracted default tools and SDK. A matching
local default release build can also use the checkout's SDK.

```sh
bash .github/scripts/host-examples.sh target/release
```

## Documentation checks

Fast and Full CI check all tracked Markdown files on every run. A source
change can invalidate a test reference even when no Markdown file changed.
The checks cover fenced code blocks, local inline links and simple anchors
derived from Markdown headings that start with `#`. External URLs and custom
HTML anchors are outside this check.

The [feature inventory](../docs/language/feature-inventory.md) uses four
columns with unique IDs, recognized statuses, a scope and evidence.
For each **Shipped** or **Partial** row, link to at least one of the following.

- A Memobits `test fn` or Rust `#[test]` function. Use its exact name as
  the link text and point to the source file.
- A Rust test suite. Use `tests` as the link text.
- An example project's README with checked output.

These checks verify references. The compiler and example jobs execute the
tests. To run the documentation checks locally from the repository root on
Linux or macOS, use Python 3.12 or later.

```sh
python -B .github/scripts/test_ci_scope.py
FORCE_COMPILER=true GITHUB_OUTPUT=/dev/null python -B .github/scripts/ci_scope.py
```

## Change routing

- Documentation-only changes outside example projects need only the routing
  and documentation checks. No Rust toolchain is required.
- Standalone projects in `examples/guide`, `examples/apps` and `examples/topics` (including README expected output/test summaries, manifests
  and other project files): build the default CLI using the Rust build cache,
  then run only selected projects through fmt, check, test, build, source run,
  Wasmi and Wasmtime. Both runtime outputs must equal the documented output.
  Every scanned project must run at least one test. The nested binary-package
  example uses the compiler jobs instead. Fast and Full CI run its Rust fixture,
  which builds the codec, locks the app and verifies standalone execution.
  Standalone inputs run formatting, type analysis and ownership checks. If projects
  have dependencies or a project is removed, use the surviving full example
  corpus conservatively. Normal tests use EOF, not invented interactive input.
- [Host examples](../examples/README.md#host-examples) in `examples/services`,
  `examples/games`, `examples/data` and `examples/libraries` select the compiler
  jobs, including the Linux [host checks](#host-examples-and-local-libraries)
  in Full CI. The standalone stdout runner cannot supply those hosts.
- Compiler, runtime, Cargo, CI, Rust tests and fixtures (including .mb fixtures
  under crates), and unknown files: retain existing compiler coverage. Full CI
  retains all workspace and lightweight CLI tests and the entire documented
  standalone example corpus. Mixed changes receive the union of checks; compiler Full CI
  already covers the standalone corpus, and the new selected-example path is also
  exercised on branch pushes when examples change.
- Manual and release/reusable runs always perform full compiler checks.
  Branch pushes compare against the merge base with main, ready PRs compare
  the checked-out merge commit to the PR base, and main pushes compare to
  the previous revision. Renames are treated as deletion plus addition.

The routing script is .github/scripts/ci_scope.py; its tests run without Rust.
The selected-example runner is .github/scripts/example-ci.py. It reuses the
compiled CLI, not a downloaded or potentially stale release binary.
A cache miss still requires a CLI build; it does not run the Rust test suite.

Use draft PRs during iterative development. Mark the PR ready for review to
start Full CI. Further ready-PR commits trigger Full CI again, cancelling stale
PR runs. Fast CI skips same-repository PR events because branch pushes already
run quick checks. The three existing Full CI matrix job names are retained:
documentation-only changes perform a cheap result step rather than compiling,
and a failed scope job fails each ready matrix job. Require successful matrix
checks before merging; branch protection is configured separately in GitHub
settings. A skipped draft matrix is not a substitute for completed tests.
Verify required check settings after rollout.

Full compiler CI avoids running the default CLI test suite twice because
workspace tests already include it. Both CLI configurations are built and
smoke-tested before the next build overwrites the executable. The shared
script is .github/scripts/cli-smoke.sh. The no-default-features CLI still has
Wasmtime as a dev dependency for tests; the lightweight production binary
does not enable it.
