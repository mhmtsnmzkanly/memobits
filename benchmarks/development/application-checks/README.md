# Application acceptance checks

From the repository root with Python 3.11+, Node, Playwright, Chromium and matching
built tools, run the following command. The defaults use the workspace release
compiler and debug runtime. Set `MEMOBITS_MB` and `MEMOBITS_RUNTIME` to override
both paths. Playwright must resolve from the script directory or `NODE_PATH`.
Use a local development machine where loopback listeners are allowed.

```sh
python3 benchmarks/development/application-checks/run.py
```

The driver prints binary hashes and removes temporary guest builds, databases
and browser profiles. An assertion or failed child process fails the run.

| Workload | Oracle | Boundary |
| --- | --- | --- |
| [CLI import](../../../examples/data/import-stream/README.md) | Independent byte fingerprint, exact totals, guest result and absence of a summary after malformed JSON | 42 alignments around the 4096-byte input block, 12 invalid cases, 1,000 and 10,000 CSV rows, binary input and loopback submission. Numeric CSV and two-field JSON only. |
| Portable import | Same compiled fixture returns 42 in Wasmi, Chromium page and Worker | Fixture uses parser sources with one-byte JSON chunks. It excludes console I/O. |
| [Stock](../../../examples/services/stock-service/README.md) | Big-endian exports and SQLite ledger checked independently | Duplicate references return 409 even after a killed process. The interruption follows a successful response. A failed write can be retried after restoring valid SQL. |
| [Board](../../../examples/services/board/README.md) | Two Chromium contexts observe state transitions from the actual server | Loopback SSE and reconnect exercise. The board requires a server. |
| [Packaged notebook](../../../crates/memobits-runner/web/platform/README.md) | IndexedDB values survive closing every tab and reopening offline in the same browser context | Same-origin stale edits use the last completed save. Keyboard save, mixed Unicode, 4096/4097 bytes and a synthetic quota exception on IndexedDB put. |

Use `--soak 600` or `--soak 3600` to extend the restarted stock process.
It checks the persisted product balance roughly once a second, with five
reads in a burst every 60 iterations. Linux reports process RSS at each burst.
These samples include the engine and host. They cannot establish peak live
guest bytes or prove leak freedom. Debug runtime timings have no release
performance guarantee. Existing policy turn limits remain in force.

Further evidence needed includes exact importer error offsets, grapheme
segmentation, partial writes, a real full disk, transaction interruption
before acknowledgement, schema migration, browser eviction, cross-version
offline upgrades, concurrent edit resolution, and long simulation runs.
