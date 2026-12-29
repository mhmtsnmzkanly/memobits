# A1 frozen behavior and two-way artifact checks

Save [behavior.py](behavior.py) with the candidate evidence. It contains all
eight source inputs, manifests and expected outcomes. Keep the saved copy
unchanged when measuring a later compiler. Supply two trusted extracted
directories, each containing `mb` and `mb-runtime` from the same build.
Use Python 3.9 or later. The script needs no third-party packages, compiler
checkout, Cargo, network access or browser.

From this directory run both profiles. Replace the example directories
with absolute paths to the corresponding tools.

```sh
python3 -B behavior.py --mode default --before "/path/to/old default" --after "/path/to/new default"
python3 -B behavior.py --mode light --before "/path/to/old light" --after "/path/to/new light"
```

Each invocation creates a temporary working directory outside the source
tree under the system temporary directory. All project builds, caches and
published files created by the probes go there. Choose a temporary directory
outside the checkout if overriding `TMPDIR`. The script executes the supplied
tools directly and removes the temporary tree when it exits.

## Evidence

Both compilers run every source case and publish Core and Component files
with their companions. Both readers in each tool pair then run each writer's
files from a separate directory without a project. This covers same-version
runs, upgrade and rollback. Core uses Wasmi and, in the default profile,
Wasmtime. Components use Wasmtime on default. On light, both readers must
refuse each Component before guest output, even with a console grant.

Both pairs must match the full frozen stderr for every refusal and trap.
The script normalizes line endings and path separators. Extra warnings,
errors, notes or source lines fail the check even if both versions emit
them. Successful commands require empty stderr.

| Input | Fixed expectation |
| --- | --- |
| cancel | Each pending task owns a list reserved for 512 u32 values. A stale reply must keep the original ticket waiting. Repeating cancellation 128 times requests at least 256 KiB cumulatively under a single 64 KiB heap page. A subsequent oversized reserve fails with length, capacity and value intact. A smaller retry succeeds and returns 42. This detects retained allocations large enough to exhaust the page. |
| console | Without the required grant, exit 1, missing console capability and empty stdout. With the grant, exactly one write of 42 followed by return value 7. |
| overflow, division | Dynamic signed addition overflow and division by zero exit 1 with empty stdout. Check the reason, line 2 and column 5. The CLI must also report RE007 and the full expression width. |
| zeros | Reciprocal signs distinguish both zeros at binary32 and binary64 widths, including negation. The program returns 42 only after all checks pass. |
| powers | The stored binary32 value of 10¹¹ is 99999997952. The stored binary64 value of 10²³ is 99999999999999991611392. At zero and two decimal places these exact integers render without an extra leading zero. The two-place spelling ends in `.00`. |
| u32, u64 | Maximum unsigned values retain their source types. Both standalone tools show the same bits as signed −1 by default and the full unsigned maximum with `--display-unsigned`. |

The script hashes both executables in each directory before use. It rejects
byte-identical pairs even in different directories or with null revision
metadata. One unchanged tool is allowed if the other changed. Different
hashes alone cannot establish which source revisions produced the tools.

Success prints JSON with the two reported version identities, the four
executable SHA-256 values under `binary_sha256`, case names,
reader checks by writer and reader, and SHA-256 values for Wasm, JSON and
WIT files. Each check counts a case, encoding, reader tool and engine or
expected refusal. Additional grant and display variants share that count.
Expect 48 checks per direction on default or 32 on light. The script verifies
that the executables and published files remain unchanged. Published file
hashes can differ across compiler versions. Verify archive provenance separately
and confirm that the two identities match the revisions under review.

A mismatch stops the run with the failing command and observed output.
Keep the failure with both identities and investigate before changing any
expectation. Record an intentional correction and its migration separately.
For broader coverage retain the [contract fixtures](../contracts/README.md)
and [numeric review](../../../docs/development/numerics.md) alongside this
sample. Passing these checks establishes no compatibility guarantee.
