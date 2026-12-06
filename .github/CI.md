# GitHub Actions CI

CI uses standard GitHub-hosted runners with read-only repository content
permission and non-persistent checkout credentials. Rust stable and Cargo.lock
are used consistently. Cache keys distinguish the target and CI tier.

| Tier | Trigger | Coverage |
| --- | --- | --- |
| Fast CI | Non-main branch pushes, fork PRs, manual | Linux; route changes, check Markdown, quick compiler checks and/or selected examples |
| Full CI | Ready PRs to main, pushes to main, manual | Linux x64, Windows x64, macOS ARM64; route changes, full existing compiler matrix or selected examples |
| Release CI | v* tags, manual | Unconditionally full reusable CI, then both optimized CLI builds and smoke tests on all three platforms |

## Change routing

- Documentation only: check changed Markdown for unclosed fenced blocks and
  simple local inline-link targets. No Rust toolchain, build, or Rust tests.
  External URLs, anchors and full Markdown linting are outside this check.
- Example projects (including README expected output/test summaries, manifests
  and other project files): build the default CLI using the Rust build cache,
  then run only selected projects through fmt, check, test, build, source run,
  Wasmi and Wasmtime. Both runtime outputs must equal the documented output.
  Standalone analysis examples receive the existing format check. If projects
  have dependencies or a project is removed, use the surviving full example
  corpus conservatively. Normal tests use EOF, not invented interactive input.
- Compiler, runtime, Cargo, CI, Rust tests and fixtures (including .mb fixtures
  under crates), and unknown files: retain existing compiler coverage. Full CI
  retains all workspace and lightweight CLI tests and the entire documented
  example corpus. Mixed changes receive the union of checks; compiler Full CI
  already covers the entire corpus, and the new selected-example path is also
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
