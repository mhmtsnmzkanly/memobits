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
python3 "$bench" crc32 4096 1048576
python3 "$bench" base64 4096
python3 "$bench" xorshift32 65536
for name in sha224 sha384 sha512 sha512_224 sha512_256 sha3_224 sha3_256 sha3_384 sha3_512 shake_128 shake_256 blake2s blake2b md5 sha1; do
    python3 "$bench" "$name" 4097 --samples 1 --warmup 0
done
```

The demos must reproduce their README transcripts on all CLI engines.
The three historical apps call `write_owned`, which imports
`memobits:console.write_str`. The Web SDK lacks that operation, so the
probe requires its exact startup refusal on both browser threads.
The current [authentication](../apps/authenticate/), [password](../apps/password/)
and [encryption](../apps/encrypt/) demos use scalar console output and run
unchanged on all six paths.

The [old](guest/before.mb) and [new](guest/after.mb) SHA-256 drivers hash the
same ASCII text (`a` repeated up to 119 times) 256 times per entry and print
the last digest once. Both use the same compiler and heap settings. The
old function fills a caller-owned array. The new driver creates a streaming
state and consumes it to produce an owned List on each iteration. The
measurements include that difference in allocation and cleanup.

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
  The default build retains diagnostics. `stdoutSha256` covers the complete
  expected CLI transcript including the result footer.
- The CLI arrays give wall time in milliseconds per fresh process, including
  startup and engine compilation. Source includes the Memobits build. Source
  and standalone Wasmi use the same interpreter. Wasmtime runs the very same
  Core file and a separately built Component. Each path must deny a missing
  console grant and exhaust one unit of fuel with RE006. Successful runs
  receive 100 billion units. `--minimum-fuel` also searches for the smallest
  accepted Wasmi Core budget. Fuel accounting depends on the engine.
- A loopback server supplies that Core file to Chromium. The
  [Web SDK](../../../crates/memobits-runner/web/README.md#web-sdk) checks its
  digest against the local build and grants console alone. [The probe](probe.mjs)
  checks the success cell for these `i32 ! Error` entries, the complete
  console output, missing grant and closed host on the page and in a module
  Worker. The drivers use scalar console output so no CLI argument or stdin
  adapter is required. `setupMs` measures host creation. `timesMs` covers
  synchronous calls including output on a reused host. `initialBytes` and
  `finalBytes` are linear memory capacities. They do not measure live allocations
  or renderer memory. New drivers reserve four heap pages.
- The defaults discard one warmup and retain three samples. Output is
  checked during warmup too. Browser clock resolution can round small calls
  to zero. Compare like paths on the same machine.

## Long streams

Use a trusted local build for the following test. It runs in the module
Worker only, with no browser instruction meter. The Python driver sets a
300-second timeout per subprocess. The stream is synthesized inside the
guest, so the rate excludes file, network and stdin costs.

```sh
python3 examples/cryptography/benchmarks/run.py crc32 16777216 104857600 1073741824 --worker-only --warmup 0 --samples 1
python3 examples/cryptography/benchmarks/run.py sha256 16777216 104857600 1073741824 --worker-only --warmup 0 --samples 1
```

## Local measurements

These are sample medians in milliseconds on Linux x86-64, with four logical
CPUs, release `mb` (SHA-256 prefix `8afba5abcacfbde8`) and Chromium
161.0.8219.4. Each row uses three samples after one warmup. Timings on
this shared host varied. A dash in a browser column means the historical
demo received the expected refusal.

| Guest | Source | Wasmi | Wasmtime | Component | Page | Worker |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Old hashing demo | 11.0 | 3.4 | 15.0 | 15.4 | — | — |
| Old CRC / Base64 demo | 10.1 | 3.1 | 13.4 | 21.6 | — | — |
| Old PRNG demo | 8.3 | 2.9 | 10.3 | 10.0 | — | — |
| Old SHA-256, 256 × 3 B | 19.1 | 10.1 | 15.2 | 16.1 | 0.4 | 0.3 |
| New SHA-256, 256 × 3 B | 98.2 | 18.2 | 109.7 | 142.4 | 0.7 | 0.5 |
| Old SHA-256, 256 × 119 B | 25.0 | 30.2 | 29.1 | 21.2 | 1.0 | 0.7 |
| New SHA-256, 256 × 119 B | 154.6 | 29.0 | 78.9 | 64.1 | 1.0 | 0.9 |
| SHA-256, 4 KiB | 27.8 | 7.7 | 55.4 | 108.4 | 0.4 | 0.1 |
| SHA-256, 1 MiB | 597.7 | 555.4 | 97.7 | 157.2 | 19.8 | 19.0 |
| CRC-32, 1 MiB | 630.1 | 570.6 | 45.7 | 44.2 | 29.8 | 30.2 |
| Base64, 4 KiB | 16.5 | 8.3 | 23.3 | 24.4 | 0.3 | 0.3 |
| Xorshift32, 65,536 draws | 7.9 | 4.7 | 5.2 | 5.3 | 0.2 | 0.1 |

| Guest | Core bytes | Component bytes | Minimum Wasmi fuel |
| --- | ---: | ---: | ---: |
| Old hashing demo | 19,980 | 20,753 | 668,634 |
| Old CRC / Base64 demo | 17,977 | 18,750 | 430,285 |
| Old PRNG demo | 7,173 | 7,949 | 59,052 |
| Old SHA-256, 256 × 3 B | 17,784 | 18,279 | 33,148,968 |
| New SHA-256, 256 × 3 B | 105,262 | 105,757 | 58,882,461 |
| Old SHA-256, 256 × 119 B | 17,902 | 18,397 | 98,341,160 |
| New SHA-256, 256 × 119 B | 105,380 | 105,875 | 101,957,021 |
| SHA-256, 4 KiB | 106,256 | 106,751 | 8,817,097 |

The 119-byte case grew from 17,902 to 105,380 Core bytes. The streaming
driver links the multi-algorithm package. The old SHA-256 driver uses only
the fixed-buffer implementation. The 3-byte batch also took more fuel
and time on each path. The larger cases show what the streaming API adds.
The old function could not accept more than 119 bytes.

The following Worker samples cover a single call each without warmup.
Every stream matched its independent Python reference. Each guest began
and ended with 1,376,256 bytes of linear memory.

| Stream | Size | Seconds | MiB/s |
| --- | ---: | ---: | ---: |
| CRC-32 | 16 MiB | 0.866 | 18.5 |
| CRC-32 | 100 MiB | 4.362 | 22.9 |
| CRC-32 | 1024 MiB | 44.542 | 23.0 |
| SHA-256 | 16 MiB | 0.607 | 26.3 |
| SHA-256 | 100 MiB | 3.461 | 28.9 |
| SHA-256 | 1024 MiB | 30.076 | 34.0 |
