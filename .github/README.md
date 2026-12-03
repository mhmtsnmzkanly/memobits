# GitHub Actions CI

CI uses standard GitHub-hosted runners with read-only repository content
permission and non-persistent checkout credentials. Rust stable and Cargo.lock
are used consistently. Cache keys distinguish the target and CI tier.

| Tier | Trigger | Coverage |
| --- | --- | --- |
| Fast CI | Non-main branch pushes, fork PRs, manual | Linux x64; formatting, lightweight workspace check and Clippy, project/syntax library tests, check_cli integration tests |
| Full CI | Ready PRs to main, pushes to main, manual | Linux x64, Windows x64, macOS ARM64; full default workspace tests, lightweight CLI suite, both debug builds and smoke tests |
| Release CI | v* tags, manual | Full CI as a reusable workflow, then both optimized CLI builds and smoke tests on all three platforms; downloadable binaries (no automatic publishing) |

Use draft PRs during iterative development. Mark the PR ready for review to
start Full CI. Further ready-PR commits trigger Full CI again, cancelling stale
PR runs. Fast CI skips same-repository PR events because the branch push already
runs the quick checks; the full matrix is not duplicated on branch pushes.
Require successful Full CI matrix checks before merging. Branch protection is
configured separately in GitHub settings. A skipped draft matrix is not a
substitute for completed tests.

Fast CI is intentionally a fixed, small selection, not a replacement for
workspace tests or automatic changed-crate detection. Full CI avoids running
the default CLI test suite twice because workspace tests already include it.
Both CLI configurations are built and smoke-tested before the next build
overwrites the executable. The shared script is .github/scripts/cli-smoke.sh.
The no-default-features CLI still has Wasmtime as a dev dependency for tests;
the lightweight production binary does not enable it.

Add future OS/target pairs to the Full and Release matrices. Add smoke commands
to the shared script. Add fast checks only when they remain quick.
