# Cryptography example measurements

Each run builds into a temporary directory and checks every result before
reporting times. Use a release `mb` with Wasmtime, Python 3.10+, Node.js and
Playwright Chromium. The three historical demos and `before` also require
Git and commit `fb46f89985466d9af88cc6017053aece4f48792e` in the local history.
Run from the repository root with `mb` on PATH. Set `CHROMIUM_PATH` to use an
installed browser. Use `--cli-only` to run without Node or Chromium.

For a quick offline check, run the following from the repository root.
The last byte crosses a chunk boundary. Add the browser paths by dropping
`--cli-only` if Playwright and Chromium are already installed.

```sh
python3 examples/cryptography/benchmarks/run.py sha256 4097 --cli-only --samples 1 --warmup 0
```

## Engine matrix

```sh
bench=examples/cryptography/benchmarks/run.py
for app in hashing crc-base64 prng-harness authenticate password encrypt; do
    python3 "$bench" "$app" --minimum-fuel
done
for side in before after; do
    python3 "$bench" "$side" 3 119 --minimum-fuel
done
python3 "$bench" sha256 4096 --minimum-fuel
python3 "$bench" sha256 0 1 55 56 63 64 65 119 120 4095 4097 65536 1048576
python3 "$bench" blake3 0 1023 1024 1025 4096 --samples 1 --warmup 0
python3 "$bench" crc32 4096 --minimum-fuel
python3 "$bench" crc32 1048576
python3 "$bench" base64 4096 --minimum-fuel
python3 "$bench" xorshift32 4096 --minimum-fuel
python3 "$bench" xorshift32 65536
for name in sha224 sha384 sha512 sha512_224 sha512_256 sha3_224 sha3_256 sha3_384 sha3_512 shake_128 shake_256 blake2s blake2b md5 sha1; do
    python3 "$bench" "$name" 4097 --samples 1 --warmup 0
done
```

The six demos must reproduce their README transcripts on all four native
paths and in both Chromium contexts. The three historical apps call
`write_owned`, which imports `memobits:console.write_str`. The trusted SDK
now reads the guest's string for that operation. The current
[authentication](../apps/authenticate/), [password](../apps/password/) and
[encryption](../apps/encrypt/) demos use scalar console output.

The [digest](guest/digest.mb) and [CRC-32](guest/crc32.mb) drivers construct
one 4 KiB block for long inputs and reuse it. Byte `i` is `i % 256`, except
for [BLAKE3 vectors](https://github.com/BLAKE3-team/BLAKE3/blob/master/test_vectors/test_vectors.json)
which use `i % 251` and only the five lengths shown above. A final
update handles the tail, including zero bytes on exact multiples. The
[Base64](guest/base64.mb) case encodes and prints the whole result, up to
4096 input bytes. [Xorshift32](guest/xorshift32.mb) starts at 1 and reports
the final state after the specified **number of draws**. It is deterministic
and unsuitable for secrets. The independent references in [run.py](run.py)
use Python's hashlib, zlib, base64 and integer arithmetic. Use
`python3 "$bench" --help` for the algorithm names. The two legacy digests
are for compatibility testing only. SHAKE128 and SHAKE256 request 32 and 64
output bytes respectively.

## Reading the JSON lines

- Core and Component records include build time in milliseconds, artifact
  size in bytes and SHA-256. The compiler hash identifies the executable.
  The default build retains diagnostics. `codeBytes` counts the Core code
  section including framing and `functionCount` counts defined functions.
  `stdoutSha256` covers the CLI transcript including the result footer.
- The CLI arrays give wall time in milliseconds per fresh process, including
  startup and engine compilation. Source includes the Memobits build. Source
  and standalone Wasmi use the same interpreter. Wasmtime runs the very same
  Core file and a separately built Component. Each path must deny a missing
  console grant and exhaust one unit of fuel with RE006. Successful runs
  receive 100 billion units. `cliFirstMs` records the first successful
  launch before any samples are discarded. `--minimum-fuel` searches for
  the smallest accepted Wasmi Core budget. Fuel accounting depends on the
  engine.
- A loopback server supplies that Core file to Chromium. The
  [Web SDK](../../../crates/memobits-runner/web/README.md#web-sdk) checks its
  digest against the local build and grants console alone. [The probe](probe.mjs)
  checks the success cell for these `i32 ! Error` entries, the complete
  console output, missing grant and closed host on the page and in a module
  Worker. The drivers require no CLI argument or stdin adapter.
  `setupMs` measures host creation, including compilation and instantiation.
  `firstMs` times the first guest invocation on the new host. `timesMs` covers
  synchronous calls including output on a reused host. `initialBytes` and
  `finalBytes` are linear memory capacities. They do not measure live allocations
  or renderer memory. New drivers reserve four heap pages.
- The defaults exclude one warmup from each timing array and retain three
  samples. With no warmup the first call also appears in the array. The
  warmup must return the expected result. Browser clock resolution can round
  small calls to zero. Compare like paths on the same machine.

## Comparing the SHA-256 implementations

The dedicated driver uses [the streaming state](../libraries/hashing/README.md)
from the same source package as the generic driver. The dedicated API
isolates SHA-256 from the other algorithms. For an independent comparison
of package placement and memory, see the [consumer probe](../README.md#source-and-binary-consumers).

Use [compare.py](compare.py) for an interleaved comparison. The optional
`--previous-mb PATH` selects a second release compiler for the historical
sources. Omitting it uses the same compiler for every variant. Both
`fb46f899` and `f04203cc` must be in local Git history.

```sh
python3 -B examples/cryptography/benchmarks/compare.py 3 119 4096 1048576
```

Each round rotates the starting variant, builds a fresh artifact for each
one and opens a fresh browser. The script checks the complete output against
hashlib and compares the Core artifact hash across rounds for each variant.
For short messages it hashes ASCII `a` repeated 3 or 119 times, 256
independent times per entry. Each entry prints its final digest once.
Larger cases hash one binary stream as described above.

| Variant | Driver | Package |
| --- | --- | --- |
| Fixed | [before](guest/before.mb) | Original `fb46f899` SHA-256 with a caller-owned array, limited to 119 bytes |
| Previous | [after](guest/after.mb), [digest](guest/digest.mb) | `f04203cc` generic `Hasher` |
| Generic | Same as previous | Current `Hasher` with SHA-256 selected |
| Dedicated | [direct](guest/direct.mb), [stream](guest/stream.mb) | Current `Sha256` without the algorithm selector |

All streaming variants consume a new state and return an owned List per
message. The dedicated path still uses an internal source dependency and
the same output allocation as the generic path. To try just one case,
run `python3 examples/cryptography/benchmarks/run.py stream 4096 --functions`.
The `--functions` option builds a separate copy with `--function-names` and
checks that its code section matches the timed artifact byte for byte.
The report lists the names and body sizes from `mb size --json`.
This measures what the compiler retains. It cannot tell how often a
function executed. The comparison fails if the dedicated path retains
any hashing package modules outside `sha`.

## Long streams

Use a trusted local build for the following test. It runs in the module
Worker only, with no browser instruction meter. The Python driver sets a
300-second timeout per subprocess. The stream is synthesized inside the
guest, so the rate excludes file, network and stdin costs.

```sh
python3 examples/cryptography/benchmarks/run.py crc32 16777216 104857600 1073741824 --worker-only --warmup 0 --samples 1
python3 examples/cryptography/benchmarks/run.py sha256 16777216 104857600 1073741824 --worker-only --warmup 0 --samples 1
python3 examples/cryptography/benchmarks/run.py stream 16777216 104857600 1073741824 --worker-only --warmup 0 --samples 1 --functions
```

## Matrix results

The 56 reports cover 49 cases with all six execution paths, a separate
offline CLI check and six large Worker streams. All outputs matched the
reference transcripts from the original run. All three historical demos
ran on the page and in a Worker. The table gives representative medians
in milliseconds.
Each CLI measurement launches a fresh process. Page and Worker times cover
calls on a reused host. Each column uses three samples after one warmup.

| Guest | Source | Wasmi | Wasmtime | Component | Page | Worker |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Historical hashing | 12.5 | 4.2 | 29.9 | 70.8 | 0.1 | 0.1 |
| Historical CRC / Base64 | 13.6 | 3.1 | 13.0 | 13.5 | 0.1 | 0.0 |
| Historical PRNG | 6.0 | 2.6 | 9.1 | 10.2 | 0.0 | 0.0 |
| HMAC | 75.9 | 4.2 | 53.4 | 30.1 | 0.0 | 0.0 |
| PBKDF2 | 32.5 | 3.7 | 27.2 | 28.2 | 0.1 | 0.1 |
| Authenticated encryption | 9.9 | 3.4 | 20.5 | 21.7 | 0.0 | 0.0 |
| CRC-32, 1 MiB | 704.9 | 678.5 | 43.2 | 42.3 | 28.5 | 30.3 |
| Base64, 4 KiB | 12.7 | 6.7 | 22.5 | 59.8 | 0.3 | 0.3 |
| Xorshift32, 65,536 draws | 7.9 | 4.5 | 4.5 | 5.0 | 0.2 | 0.1 |

| Demo | Functions | Code bytes | Core bytes | Component bytes | Minimum Wasmi fuel |
| --- | ---: | ---: | ---: | ---: | ---: |
| `hashing` | 27 | 10,259 | 19,980 | 20,753 | 668,634 |
| `crc-base64` | 11 | 13,633 | 17,977 | 18,750 | 430,285 |
| `prng-harness` | 16 | 3,820 | 7,173 | 7,949 | 59,052 |
| `authenticate` | 46 | 20,262 | 41,562 | 42,057 | 1,160,370 |
| `password` | 47 | 22,325 | 46,174 | 46,669 | 1,357,199 |
| `encrypt` | 17 | 15,839 | 33,633 | 34,130 | 689,198 |

### SHA-256

The release executables had SHA-256 prefixes `8afba5abcacfbde8` for
Fixed and Previous, and `36ce67455e604ab2` for Generic and Dedicated.
Both ran on Linux x86-64 with four logical CPUs and Chromium 161.0.8219.4.
The historical comparison includes changes to both compiler and package.
Generic and Dedicated share one compiler and one package. All variants
use the current browser SDK.

| Input | Variant | Functions | Code bytes | Core bytes | Component bytes | Minimum Wasmi fuel |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| 256 × 3 B | Fixed | 19 | 9,165 | 17,784 | 18,279 | 33,148,968 |
| 256 × 3 B | Previous | 58 | 56,431 | 105,262 | 105,757 | 58,882,461 |
| 256 × 3 B | Generic | 60 | 57,103 | 106,505 | 107,000 | 32,253,832 |
| 256 × 3 B | Dedicated | 33 | 11,339 | 21,796 | 22,291 | 28,507,630 |
| 256 × 119 B | Fixed | 19 | 9,165 | 17,902 | 18,397 | 98,341,160 |
| 256 × 119 B | Previous | 58 | 56,431 | 105,380 | 105,875 | 101,957,021 |
| 256 × 119 B | Generic | 60 | 57,103 | 106,623 | 107,118 | 69,765,768 |
| 256 × 119 B | Dedicated | 33 | 11,339 | 21,914 | 22,409 | 67,398,090 |
| 4 KiB | Previous | 60 | 56,847 | 106,256 | 106,751 | 8,817,097 |
| 4 KiB | Generic | 62 | 57,513 | 107,493 | 107,988 | 7,324,392 |
| 4 KiB | Dedicated | 34 | 11,702 | 22,741 | 23,236 | 7,067,864 |
| 1 MiB | Previous | 60 | 56,851 | 106,260 | 106,755 | — |
| 1 MiB | Generic | 62 | 57,517 | 107,497 | 107,992 | — |
| 1 MiB | Dedicated | 34 | 11,706 | 22,745 | 23,240 | — |

Fuel search was omitted for 1 MiB. The two generic drivers retain `sha`,
`wide`, `sponge`, `blake`, `tree`, `legacy` and `digest` from the hashing
package. The dedicated driver retains only `sha` from that package.

The next table gives medians in milliseconds across three rounds. Each
round starts fresh processes. The CLI columns use nine timed runs per
variant. Page cold time adds SDK setup to the first invocation in each
fresh browser. The Worker starts a fresh instance after the page run, so
the engine may reuse compiled code. Worker setup and its first call are
shown separately. Warm columns cover nine subsequent calls per path.
Browser startup and message transfer are excluded. Short calls approach
the timer resolution on this shared host. Each 3-byte or 119-byte timing
includes 256 operations.

| Input | Variant | Source | Wasmi | Wasmtime | Component | Page cold | Page warm | Worker setup | First call | Warm call |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 256 × 3 B | Fixed | 23.0 | 16.0 | 20.3 | 22.5 | 4.5 | 0.9 | 0.6 | 0.3 | 0.4 |
| 256 × 3 B | Previous | 39.4 | 14.4 | 100.1 | 129.9 | 6.5 | 0.7 | 0.8 | 0.6 | 0.5 |
| 256 × 3 B | Generic | 79.5 | 15.5 | 115.0 | 91.2 | 3.5 | 0.6 | 0.8 | 0.5 | 0.5 |
| 256 × 3 B | Dedicated | 19.2 | 10.8 | 23.3 | 20.9 | 3.0 | 0.5 | 1.9 | 0.4 | 0.4 |
| 256 × 119 B | Fixed | 50.7 | 21.1 | 16.8 | 23.0 | 7.0 | 0.8 | 2.6 | 0.9 | 0.8 |
| 256 × 119 B | Previous | 62.3 | 24.6 | 57.6 | 82.0 | 9.3 | 1.0 | 0.5 | 1.1 | 0.9 |
| 256 × 119 B | Generic | 60.1 | 26.3 | 79.6 | 64.1 | 4.8 | 1.0 | 0.6 | 1.0 | 0.9 |
| 256 × 119 B | Dedicated | 28.4 | 18.8 | 19.3 | 28.3 | 5.1 | 1.3 | 0.6 | 1.0 | 0.9 |
| 4 KiB | Previous | 24.9 | 6.0 | 49.8 | 48.5 | 2.4 | 0.4 | 0.5 | 0.2 | 0.1 |
| 4 KiB | Generic | 27.8 | 5.4 | 49.3 | 49.6 | 1.9 | 0.4 | 0.5 | 0.2 | 0.1 |
| 4 KiB | Dedicated | 12.6 | 4.9 | 16.2 | 16.7 | 1.6 | 0.4 | 0.3 | 0.2 | 0.1 |
| 1 MiB | Previous | 655.2 | 597.9 | 126.5 | 125.6 | 30.8 | 19.4 | 1.1 | 18.8 | 19.3 |
| 1 MiB | Generic | 605.4 | 574.8 | 124.2 | 133.0 | 32.4 | 20.9 | 0.6 | 19.7 | 19.7 |
| 1 MiB | Dedicated | 603.8 | 607.9 | 68.2 | 73.4 | 24.3 | 18.6 | 0.4 | 22.0 | 18.5 |

At 1 MiB the dedicated artifact was about 79% smaller than the current
generic one. Its median fresh Wasmtime run dropped from 124.2 to 68.2 ms.
On Wasmi it took 607.9 versus 574.8 ms, so smaller code did not consistently
predict a faster run. The current generic driver used less fuel than the
previous generic driver for both short inputs despite a larger artifact.

### Long Worker streams

One call per size without warmup. The 56-case matrix includes CRC-32
and generic SHA-256. The dedicated SHA-256 driver adds three more calls.
All nine matched the independent Python references. Each guest began
and ended with 1,376,256 bytes of linear memory.

| Stream | Size | Seconds | MiB/s |
| --- | ---: | ---: | ---: |
| CRC-32 | 16 MiB | 0.638 | 25.1 |
| CRC-32 | 100 MiB | 4.189 | 23.9 |
| CRC-32 | 1024 MiB | 47.047 | 21.8 |
| Generic SHA-256 | 16 MiB | 0.318 | 50.4 |
| Generic SHA-256 | 100 MiB | 1.958 | 51.1 |
| Generic SHA-256 | 1024 MiB | 19.777 | 51.8 |
| Dedicated SHA-256 | 16 MiB | 0.409 | 39.1 |
| Dedicated SHA-256 | 100 MiB | 2.716 | 36.8 |
| Dedicated SHA-256 | 1024 MiB | 28.122 | 36.4 |

At 1 GiB the dedicated call took 28.122 s and the generic call took
19.777 s. These long runs used separate batches on a shared host, with
only one sample per size. Use the interleaved runs above to compare
startup and repeated calls.

## Balanced SHA-256 pairs

On Linux with GNU time at `/usr/bin/time`, run these commands with the release
compiler on PATH. Keep other heavy jobs idle. A full 16 MiB paired Worker
experiment is also available by passing 16777216 to paired.py.

```sh
bench=examples/cryptography/benchmarks
python3 "$bench/paired.py" 119 1048576 > pairs.jsonl
for case in sha256 stream; do
    python3 "$bench/run.py" "$case" 16777216 104857600 --worker-only --warmup 1 --samples 1
done
```

The short drivers hash 256 independent messages each and print only the last
digest. The streaming drivers reuse a generated 4096-byte chunk and finalize
once. All use the same 64 scalar writes and four fixed heap pages. Each case
is compiled once per format. Its result and output must match hashlib on
every measured invocation. The browser checks the Core descriptor. Component
bytes have their own identity.

Arm A uses Hasher. Arm B uses Sha256 except in the control where both arms
run exactly the A artifact. Two consecutive sessions reverse starting order
and swap the control and comparison blocks. Each block contains twelve
adjacent pairs. CLI times include fresh processes, loading and engine
compilation. GNU time records one extra process per arm outside the comparison.
Worker samples use a fresh Worker and instance per arm per pair in one
browser per block. Each observation is the median of three calls after three
warmups. Setup and first-call times are separate. Initial and final memory
are linear capacities, not live bytes. Neither guest allocation counts nor
peak guest memory are measured.

Read `medianRatio` as the median of twelve within-pair B/A ratios, with a
descriptive percentile interval from 4000 pair resamples (seed 42). Check both
sessions and A/A noise before attributing a change. The longer one-shot
screens are correctness checks and cannot establish a performance trend.

At 40c1ecb0 on Linux x86-64, release mb and Chromium 161.0.8219.4,
the two sessions gave these median paired time ratios (dedicated / generic).
This compares API choices under one compiler, with no change to defaults.

| Work | Wasmi | Wasmtime | Component | Worker |
| --- | --- | --- | --- | --- |
| 256 × 119 bytes | 0.926 / 0.918 | 0.366 / 0.352 | 0.353 / 0.362 | 0.894 / 0.889 |
| 1 MiB | 1.015 / 1.017 | 0.453 / 0.637 | 0.573 / 0.423 | 0.964 / 0.933 |

A/A median ratios spanned 0.976–1.034. At 1 MiB both Wasmi intervals
and the first Worker interval crossed 1. Smaller modules improved cold
Wasmtime and Component runs in both sessions. This does not isolate JIT
time or prove a warm streaming improvement. The 16 and 100 MiB Worker
screens passed with 1,376,256 bytes at entry and exit under concurrent load.

### Follow a sampled function

Build the two development tools sequentially from the same checkout as
the release CLI. Use the same browser prerequisites as the paired driver.

```sh
cargo build --locked -p memobits-compiler --example ir_cost
cargo build --locked -p memobits-wasm --example core_cost
python3 -B examples/cryptography/benchmarks/hotpath.py --mb target/release/mb > profile.jsonl
```

This is a separate Chromium page run with function names enabled.
Each 1 MiB case verifies its transcript on all 27 calls, including three
warmups. The DevTools CPU profile includes initial setup and warmup.
The report joins sampled names with all matching pre-pass application
IR functions and Core function indices. Empty matches are possible for
helpers and renamed functions. Require a unique match before comparing
one body. The two compilers must have the same source revision.

The IR summary counts instruction sites. Flags are conservative for calls
and exclude terminators, local lifetime and operand access modes. The Core
summary counts body bytes excluding the length prefix, declared locals
excluding arguments, direct and indirect calls, if/br/br_if/br_table,
non-atomic scalar loads/stores and bulk copy/fill sites. Neither count gives
the number of dynamic calls, live allocations or bytes copied. Sample hits
are observations of the executing frame. Do not use these runs for timings.
