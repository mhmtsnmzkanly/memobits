# Dispatch Desk data restoration

This is the Web storage part of [A3](../../../docs/development/alpha.md#a3-clean-installation-and-rollback).
Run it alongside the [installation and compatibility checks](../verify/README.md#compatibility-rehearsal)
for each pair of matching profiles. Use absolute installation roots for
`previous` and `current`. Both need an installed Web SDK. Start at the
repository root with Python, Node, Playwright and its Chromium available
as in the Web upgrade check.

```sh
node benchmarks/development/alpha/restore.cjs \
  --previous-mb "$previous/mb" --previous-sdk "$previous/share/memobits/web" \
  --current-mb "$current/mb" --current-sdk "$current/share/memobits/web" \
  > "$report"
```

Set `report` to a fresh output path. The harness copies both trusted
installations and the unchanged [Dispatch Desk](../dispatch-desk/README.md)
fixture to temporary directories. It builds sequentially, then serves
the two staged bundles under distinct paths on one ephemeral loopback
origin. Each execution mode uses its own temporary Chromium context.

1. Save a northbound order in the previous app. Stop the session and
   back up the committed 51 bytes from IndexedDB to a private file.
   Reopen the previous app and record its visible text.
2. Open the current app. Abort the first board write after the browser
   accepts the put request. Require the failure message, unchanged board
   and byte-identical stored data. Retry and save a southbound order.
3. Return to the previous bundle. Confirm the second order survives
   this switch. Close the app and restore the file in a new transaction.
4. Reopen the previous bundle, compare all visible body text at readiness
   and compare the persisted bytes after shutdown with the original.

A successful exit emits one JSON object. Hashes use SHA-256. The bundle
digest covers the file names and digests of the guest, descriptor, policy
and emitted JavaScript modules. Identical builds are reported explicitly.
Each page and Worker check records the launched guests, closed sessions,
storage hashes and UI text hashes. Failures exit nonzero. Backups and
staged files are removed on exit.

The harness uses the SDK session API directly and blocks service workers.
It exercises one known record and a compatible board format in one tab.
It does not test PWA cache updates, schema migrations, multi-tab races,
browser eviction, disk exhaustion or user-facing backup tools. Transaction
abortion is injected on the page where the SDK storage broker runs in both
modes. Only disposable browser data is touched.
