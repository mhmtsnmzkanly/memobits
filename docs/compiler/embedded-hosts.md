# Compile once for native and web hosts

Start with a [fixed packet](../../examples/apps/batch-summary/README.md),
[UTF-8 configuration](../../examples/apps/embedded-config/README.md) or
[binary image](../../examples/apps/embedded-image/README.md). Each example
returns an i32 and requests no permissions. These projects select fixed memory
and the CLI entry profile. A host can run the same Core bytes if it supplies
the required imports and grants. The Component is a separate build.

## Reproduce

Use a default Rust build, Python 3, Node with Playwright on its module path,
and an installed Playwright Chromium. Run from the repository root.

```sh
cargo build --locked -p memobits-cli -p memobits-runner --bins --example web_descriptor
python3 docs/compiler/tools/embedded_hosts.py
```

Append `--save DIR` to the Python command to retain binaries, descriptors
and results in a new directory. The [probe](tools/embedded_hosts.py) copies the projects to a temporary
directory. It checks source execution, produces one Core and one Component
per project, checks the asset bytes in Core and deletes the project copies.
It runs the Core artifact on Wasmi, Wasmtime, Chromium and a module Worker.
The browser computes the digest independently in both contexts before
invoking the entry 101 times. The native Component run uses Wasmtime.
The descriptor comes from the built artifact. Deliver it over a trusted
channel since a checksum alone cannot authenticate its publisher.

## Reference measurements

The baseline was `36a28fee`. These Linux results use the default build flags.
An exact digest identifies the tested artifact. Revisions or different build
settings can change metadata and the digest. The probe compares hosts within
one run and does not require future compilers to reproduce these digests.

| Input | Expected return | Core bytes | Declared min/max pages | Core SHA-256 |
| --- | ---: | ---: | --- | --- |
| Packet `[255,3,12,18,12,255]`, window `[2,5)` | 42 | 5143 | 17/17 | `cddb66f508a55dab9e6091d4ef5de1efb2b9d686ddac414cdf22b9ae92703bb4` |
| JSON numbers 12 and 30 | 42 | 8792 | 17/17 | `efa230fc01b235701958e3314a852169c674e5c6bdaddb44897397c22d1c378e` |
| 69-byte PNG, sum of all octets | 4282 | 1002 | 17/17 | `9f133f4d136a6db4f65798a3f59ece74e975a2c16e9ea39ff4d218faa4d7e003` |
| Required env, WORKDIR alias | 42 native, denied on web | 1672 | 17/65535 | `10a48955abf980815061bde6924b05ea3d93c6278cebda812e246cdf1cafc345` |

The JSON SHA-256 is `c149050c5ed2bc3cb721c72100b7faf4e33c860092a35898bfd5f6de27586c63`.
The PNG SHA-256 is `bbf85e31db0a091130bb5f86972332bd6b72edbd324f16977d49d353ed642d22`.
Each occurs byte-for-byte once in its Core module. The image sum provides
a separate guest result. The JSON scanner accepts exactly two nonnegative i32 fields, rejects
duplicates and trailing bytes and checks overflow. Input is capped at
128 bytes. The example implements only this schema. Seventeen fixed pages
equal 1,114,112 bytes of linear memory. The memory section describes limits,
not live allocations or host RSS. Private memory stays private. The browser
probe reports elapsed time including initialization and checks, with
no throughput or cross-engine speed claim.

## Size and compatibility checks

Two different files containing the same 2 MiB sequence (bytes 0 through
255 repeated 8,192 times) produced a single payload. The guest checked both
lengths, the first and last bytes and an out-of-range read. Building in two
different directories produced the same digest within each policy. After
deleting the source files both engines returned 42.

| Allocator | Core bytes | Minimum/maximum pages | SHA-256 |
| --- | ---: | --- | --- |
| Fixed | 2098533 | 49/49 | `4a13656f1e0aecdea1b7622db88a0370bfe880f56b95406bfa9d73a4e67fe6ba` |
| Growable | 2098532 | 49/49 | `02f4fec8557f7faf11f2af54afe286a99cb35d212d7d4a7bc4db3df0e589273a` |

This workload needs no growing owner. Check the emitted limits even when
the manifest permits growth. The [resource suite](../../crates/memobits-cli/tests/embedded_resources.rs)
also exercises repeated paths, edits, invalid UTF-8, name shadowing, package
locks, inaccessible files and invalid descriptor operations. The
[stack suite](../../crates/memobits-wasm/tests/stack.rs) checks page-limit
diagnostics before module emission.

The existing `pulse.wasm` and `keys.wasm` artifacts ran without recompilation.
With all grants, native Wasmi and Wasmtime returned 42 and 0 respectively
for pulse and keys. With only the required grants the web probe returned
1 and 0 on both threads. Pulse checks optional grants in order. See the
[grant table](../../crates/memobits-runner/web/README.md#shared-semantics).
The working directory alias uses the existing environment import. Neither
new static resources nor this alias changes the artifact format.

## Host boundary

| Service | Native CLI | Browser and Worker |
| --- | --- | --- |
| Startup | Header requirements intersect with explicit grants. | Trusted descriptor, SHA-256, explicit allow list and actual providers. |
| Console | stdin, stdout, stderr, flush and terminal status | Selected synchronous output callbacks. No interactive stdin provider. |
| Arguments and environment | Tokens after `--`, named UTF-8 values, optional working directory alias | Unsupported imports fail at startup. |
| Files | Explicit named snapshots and output grants. No guest paths. | No filesystem provider. Embedded data needs none. |
| Time and randomness | Independent wall, monotonic and random grants | Explicit providers using browser APIs. |
| Exit and failures | `--exit-code` opts into guest status. Missing required grants fail startup. | Scalar results and exceptions. Guest traps invalidate the instance. |
| Integration | Native runner, fuel and [host options](../../crates/memobits-cli/README.md) | [Web SDK](../../crates/memobits-runner/web/README.md), explicit callbacks, bounded copies and close. No implicit DOM or fuel. |

The acceptance probe builds an additional environment-dependent application.
Both native engines deny `--allow all` alone and return 42 with
`--allow-cwd WORKDIR`. Both web contexts reject the required env service
before execution, even when the allow list includes it. The SDK contract
tests also exercise grant rejection, digest mismatches, custom callbacks,
out-of-range buffers and invalidation after traps. Use trusted bounded guests only.
A synchronous guest can block its thread. Cloudflare Workers, game engines,
deployment and a virtual filesystem are outside this contract.

See [static resources](../language/static-resources.md), the
[Core review](../language/core-capability-review.md), the
[prior portability audit](../memobits-portability-audit.md) and
[earlier measurements](portable-round.md) for scope and historical evidence.
