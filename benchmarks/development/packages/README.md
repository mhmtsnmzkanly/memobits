# Local package rehearsal

Run from the checkout on a POSIX system with Python 3.9+ and the release CLI.

```sh
MB="$PWD/target/release/mb" python3 benchmarks/development/packages/run.py
```

The script creates disposable projects, runs each accepted Core consumer on
Wasmi and Wasmtime and checks exact results. All sizes below are bytes from
the release CLI used at 40c1ecb0. They are observations, not format guarantees.

| Export | Internal source | Isolated source | Embedded binary |
| --- | ---: | ---: | ---: |
| i32 → i32 | 1934 | 2482 | 2482 |
| owned List of i32 → same | 2004 | 3671 | 3671 |
| borrow List of i32 → i32 | 1885 | 3544 | 3544 |
| i32 → optional List | 2463 | LE900 primitive payload | same |
| borrow List → optional List | 2532 | LE900 owned scalar parameters | same |
| nested owned List → same | 2941 | 4626 | 4626 |
| function value → i32 | 2326 | LE900 external function ABI undefined | same |

Rejections occur at consumer build for isolated source and producer build
for binary. Keep these calls internal. Changing only a borrowed parameter
to a scalar still leaves an optional list payload unsupported. The
[Component contract](../../../docs/language/component-model-contract.md)
has its own WIT surface. Only the scalar release application's Component
is executed here. The matrix checks list lengths and scalar outputs, not
allocator liveness, partial copy failure or deep element equality.

## Update and rollback

The old consumer accepts A (0.1.0, result 2) and B (0.1.1, result 3).
An extra parameter in C (0.2.0, result 4) requires the new caller. Both
crossed arities with A and C fail at build with TE010. Missing manifest,
corrupt lock, renamed dependency, second path alias and cycle are tested
before launch with a locked build. The rename and alias checks detect a
changed graph, without claiming those graphs are invalid under a new lock.

The harness retains the entire A directory and stages B separately. It
requires a stale-lock rejection, checks the single changed dependency edge
and unchanged root in the diff, then refreshes and builds with the lock.
A remains executable before activation. A local symlink swap selects B
and then A for fresh invocations. This simulates interruption before
activation. It provides no crash durability, live migration or permission
approval service. Inspect all source, manifest and capability changes
before a real update. A separate root with changed file times and cold
then warm cache must reproduce both Wasm files, WIT and two JSON companions
byte for byte. External loader substitution is untested.

## Two source libraries

The [encoding and checksums examples](../../../examples/cryptography/README.md)
each supply a CLI plus a shared generated importer. The CLI probes check
hex output and Adler-32 for A. The importer decodes hex 41 and checks
Adler-32 on the resulting byte. Its inputs are fixed and it requests no
host access. The CLI caps input at 1 MiB (4096 bytes for Base58).
These are local example packages, with no separate distribution license
or independent release commitment established here.

With function names enabled the checksum-only application takes 2525
bytes. Merely declaring encoding takes 2535 bytes. Standard sections
are byte-identical, including 1515 bytes of code. Activating decoding in
the importer gives 11860 bytes, including 7099 code and 307 data.
The driver prints each section separately, including repeated custom
sections. This measures one direct-call workload. It does not establish
general reachability for callbacks, cleanup paths or dynamic dispatch.
