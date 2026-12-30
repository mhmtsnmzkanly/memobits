# Local installation and compatibility checks

Use Git, Python 3.11+ with SQLite, stable Rust and a checkout with Cargo.lock.
Allow loopback and use a temporary directory outside the checkout. Start at
the repository root with at least 40 GiB free and run builds sequentially.
These commands use Bash. On Windows use the matching native Python and
toolchain. The runner recognizes .exe automatically.

```sh
verify=benchmarks/development/verify/run.py
cargo build --locked -p memobits-cli --bin mb -p memobits-runner --bin mb-runtime --example web_descriptor
python3 -B "$verify" --bin target/debug --mode default --compat
cargo build --locked --target-dir target/light -p memobits-cli -p memobits-runner --no-default-features
python3 -B "$verify" --bin target/light/debug --mode light --compat
```

Point `--bin` at a matching pair of existing binaries to skip building.
For the [Chromium checks](../../../crates/memobits-runner/platform/README.md)
make Node's Playwright package resolvable from the platform directory and
install its matching Chromium Headless Shell. Use the default build above.

```sh
python3 -B "$verify" --bin target/debug --mode default --browser --compat
```

With the [release ZIP](../../../.github/CI.md#release-bundles) extracted,
point `--bin` at the directory containing both executables and `share/`.
For `--browser`, the runner copies `share/memobits/web` beside the
installed tools and uses `mb build --web` on the Inventory fixture.
The report records the installed builder digest as `tools.web_builder`.
For a development directory without that SDK tree, the runner uses the
checkout's builder and the supplied `examples/web_descriptor` executable
and records `tools.web_descriptor`.

Each call copies mb and mb-runtime into an empty installation and runs them
from a fresh working directory. It checks the [numeric example](../../../examples/topics/numeric)
and [guide](../../../examples/guide/README.md) from source and standalone Core,
compares the test summary with the guide, and builds a Component with WIT.
Both executables must run the Component on default builds and refuse it with
the missing Wasmtime diagnostic on light builds. Core runs explicitly use
Wasmi and, on default builds, Wasmtime. Failures end the run immediately.

The inventory guest uses a loopback origin and fresh SQLite database per
native case. The sample returns 42 and writes the two counts at key 7.
The empty warehouse case stores four zero bytes at key 7 and returns
131069, above the largest valid total. Zero denotes a pending turn.
Removing
the network grant must yield -1 with no stock request or stored value.
A three-byte snapshot returns -2, a reserved count -3 and a missing HTTP
resource -1. Each allowed case must reach the local endpoint. Invalid input
must leave the fresh native database empty.
With `--browser`, the Web builder supplies one Wasm file for native, Chromium
page and Worker execution. The [existing browser driver](../../../crates/memobits-runner/platform/verify.cjs)
checks the byte digest, results, closure and resource counts. This subset
complements the [CLI smoke](../../../.github/scripts/cli-smoke.sh) and full
platform suite.

## Reading the report

Save stdout as one JSON object per invocation. On failure the command exits
nonzero with diagnostics on stderr. Schema 1 records the checkout revision
and dirty flag, executable SHA-256 hashes, OS, architecture, requested build
mode, selected engines, guide count, completed checks, skipped options,
inventory input and policy hashes, and browser version when requested.
The revision identifies the checkout. Rebuild for provenance of the binaries.
Keep reports and raw timings outside the checkout. Record each platform
independently, including any unrun systems.

## Compatibility rehearsal

`--compat` adds a minimal hand-encoded Core module exporting main that
returns 42 with a frozen v2 header and matching locator. The rejected
fixture changes only the version byte to 1. Keep these fixtures independent
of the compiler writer. The runner copies the [codec project](../../../examples/apps/binary-package/README.md)
into four fresh directories for internal source, isolated source, bundled
binary and external binary dependencies. It rejects a v1 lock, refreshes
and checks the lock, verifies the chosen linkage, and checks that a failed
locked rebuild preserves all previous files.

The rehearsal removes the copied sources, archives each output directory,
then restores into a separate location. It rejects a mismatched locator and
a substituted external dependency before restoring a clean copy and running
it on each enabled Core engine. It also archives and verifies the guide
Component with JSON and WIT. Archives are temporary. For an actual upgrade
keep the prior installation, sources and complete artifact sets separately,
following the [upgrade procedure](../../../docs/compatibility.md#upgrade-procedure).
By default the rehearsal uses the selected binaries throughout. Cross-release execution
requires a separately identified prior toolchain.

Run the repository tests as separate gates for package and entry metadata,
provider negotiation, bundles, standalone limits and Component host WIT.

```sh
cargo test --locked -p memobits-package-abi -p memobits-entry-abi -p memobits-host -p memobits-runtime -p memobits-runner --lib --test standalone --no-fail-fast
cargo test --locked -p memobits-cli --test wit_hosts
```

For comparison with a second trusted installation of the same feature
profile, add `--previous-bin /absolute/previous/bin` to a `--compat`
command. The runner records both pairs of executable hashes. In fresh
directories it tests prior writer → current runtime and current writer →
prior runtime, including the frozen fixtures and all four package modes.
Both installations must support the same CLI commands. By default both
writers compile the checkout's examples. The test does not establish
long-term binary compatibility.

### Owned byte lists across package versions

The same `--compat` invocation also builds the [byte codec](owned-bytes/codec/src/api.mb)
and a [caller](owned-bytes/app/src/main.mb) with separate one-page fixed
heaps. The caller sends an empty owned `List<u8>` and then eight lists of
16,387 bytes with spare capacity. It checks the returned length and every
byte, including zero and 255, across two 8 KiB boundaries. The repeated
payloads exceed either heap if each transfer leaks its entire buffer.
The runner removes the staged sources, archives and restores the application,
checks that its external Wasm sidecar exactly matches the library writer's
SHA-256 digest and requires 42 on each enabled Core engine.

With `--previous-bin`, the same library artifact goes to both compilers in
each direction. The checks appear as `owned-bytes/writer-app/<engine>`
or `owned-bytes/reader-app/<engine>` in the corresponding report array.

| Report array | Library compiler | Application compiler | Runtime |
| --- | --- | --- | --- |
| `checks` | Current | Current | Current |
| `upgrade` | Previous | Previous, then current | Current |
| `rollback` | Current | Current, then previous | Previous |

Both installations must support isolated external binary dependencies and
owned primitive lists. This check targets the Core package bridge. Component and browser
transfers have separate contracts.

### Rehearsing an older guide

The compiler at `09076378` predates the guide's owned record parameter
defaults. To test artifacts from that writer, extract its entire guide,
including the README and assets. Set `candidate` and `previous` to the
matching default installation directories. Run from the checkout root.

```sh
(
  set -eo pipefail
  scratch=$(mktemp -d)
  trap 'rm -r -- "$scratch"' EXIT
  git archive 09076378 examples/guide | tar -x -C "$scratch"
  python3 -B benchmarks/development/verify/run.py --mode default --compat \
    --bin "$candidate" --previous-bin "$previous" \
    --previous-guide "$scratch/examples/guide"
)
```

Use `--mode light` for two light installations. Only the upgrade run
(previous writer → current runtime) uses the supplied guide. Its test
summary must match its own README (432 tests at `09076378`). The current
run and rollback use the checkout's guide (433 tests when the record
example was added). All other sources stay the same. A failure stops the
rehearsal without retrying with different sources.

The JSON report keeps `guide_tests` for the current run. Each entry in
`guides` (`current`, `upgrade`, `rollback` when requested) records `source`
(`checkout` or `previous-guide`), `tests` and a `sha256` digest of the staged
guide before compilation. The digest covers the sorted JSON mapping of
relative paths to file hashes, excluding build targets. Record the chosen
revision alongside the report.

## Inventory Web upgrade rehearsal

Use Node 20+, Playwright with its matching Chromium Headless Shell, and
Python 3 for the Web builders. Make Playwright resolvable from the
[platform directory](../../../crates/memobits-runner/platform/README.md)
or through `NODE_PATH`. Supply two trusted release executables and their
Web SDK directories. Each SDK must contain `host.mjs` and
`platform/build.py`. Both tools must support `mb build --web` and the
[current Inventory fixture](../../../crates/memobits-runner/platform/inventory).
Set `previous` and `current` to the absolute installation directories
containing `mb`. Run from the repository root.

```sh
report=$(mktemp)
node benchmarks/development/verify/web-upgrade.cjs \
  --previous-mb "$previous/mb" --previous-sdk "$previous/share/memobits/web" \
  --current-mb "$current/mb" --current-sdk "$current/share/memobits/web" >"$report"
```

For two local release builds using the same checkout SDK, pass
`"$PWD/crates/memobits-runner/web"` for both SDK arguments. The script copies
each installation and the fixture into temporary directories, builds the
two sites sequentially and serves only staged assets and a blank test page
on an ephemeral IPv4 loopback port. It leaves the input installations and
sources unchanged. Each case starts with a fresh Chromium storage context.

The JSON report identifies the executable, builder, descriptor, policy,
guest and published JavaScript module hashes. The two writers, two staged
hosts and page and dedicated Worker execution give eight combinations.
Each runs six checks.

- A matching guest and descriptor must return 42, request stock once and
  store the four input bytes at IndexedDB key 7.
- Without the network grant, expect -1, no stock request and no database.
  Without storage, expect -1 after one stock request and no database.
- Exchange the two writers' descriptors. Different guest digests must
  fail before the first turn. Byte-identical guests accept either matching
  descriptor.
- Corrupt the descriptor digest, then separately append a valid empty
  Wasm custom section while retaining the original descriptor. Both must
  fail the digest check without HTTP or storage effects.

The driver checks the turn sequence, closed session, empty queue, released
handles and terminated Worker where applicable. A failure exits nonzero.
`identicalHosts: true` means both sets of published JavaScript modules
had the same hashes. That run exercises one host implementation and cannot
establish compatibility across distinct SDK versions. `identicalGuests`
similarly distinguishes a repeated artifact from a guest upgrade. The
rehearsal covers Inventory's Web session contract only.

### Candidate pair identity

Before running guests the verifier compares both current tools' JSON
identities, including the requested profile, engines, target, version,
revision and the [declared format versions](../../../docs/compatibility.md#independent-versions).
The report includes the shared identity in `candidate`. Two null revisions
are allowed for development builds. They cannot establish a common source
commit. Keep both binary hashes and use revision-stamped builds for a release.
The historical pair still uses hashes because early tools lack a version
command. Exercise mismatches with
`python3 -B benchmarks/development/verify/test_identity.py`.
