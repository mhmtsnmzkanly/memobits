# PNG converter

Run from this directory with a release `mb` on PATH. Grant console and
args. Use binary redirection and `--exit-code` to keep stdout clean.

```sh
printf '\000\000\000\001\000\000\000\001\377\000\000\377' > red.rgba
mb run --allow console,args --exit-code -- encode < red.rgba > red.png
mb run --allow console,args --exit-code -- decode < red.png > copy.rgba
cmp red.rgba copy.rgba
```

The first eight bytes are big-endian width and height. Each pixel then
takes four bytes in red, green, blue, alpha order. Exit 2 indicates
missing arguments or an invalid command. Exit 3 covers unsupported,
invalid and over-budget data. See the [library limits](../../libraries/png/README.md)
before trying third-party images.

## Tests

```sh
mb test --allow console
python3 verify.py
python3 verify.py --browser
```

The three guest tests cover round-trip pixels, invalid lengths and
the 65,535-byte block boundary with an insufficient output budget.
Python 3 checks a single CLI artifact on Wasmi and Wasmtime against
independent zlib streams, CRCs and expected pixels. It tests all five
filters, split IDAT, stored/fixed/dynamic blocks, malformed trees, extra
streams, truncation, invalid sizes and refusal without stdout. The
browser option requires Node, Playwright and Chromium. It builds a
separate console-only consumer with 48 × 35 embedded pixels, deletes
its input assets and verifies every byte after decode and re-encoding
on both CLI engines and Chromium page and Worker. The Worker reuses
the [trusted example harness](../../cryptography/benchmarks/browser.cjs).
It does not expose arbitrary uploaded files.

## Dedicated browser converter

Run `node worker/verify.cjs` for a one-pixel fixture or
`node worker/verify.cjs /absolute/path/to/frame.rgba` for an RGB frame in the
same width/height-prefixed layout. This builds the [two-export
wrapper](worker/src/main.mb) and locally serves only the selected input,
trusted module and required scripts. The Chromium check rejects malformed
and over-budget inputs, aborts a job after the Worker signals readiness,
then compares every byte after encoding and decoding in fresh Workers.

Use [convert](worker/client.mjs) from a browser module. Place the trusted
[session adapter](../../../crates/memobits-runner/web/list-session.mjs),
[Worker](worker/codec.mjs) and Core library built by
`mb build --lib --core --project worker/project.toml --output codec.wasm`
beside the client script. Serve them over HTTP with module scripts as
JavaScript. The caller retains its array.

```js
const controller = new AbortController();
const file = await convert("encode", frame, {signal: controller.signal});
const restored = await convert("decode", file);
```

Calling `controller.abort()` from another event terminates that job's
dedicated Worker. A ten-second page timer also terminates overdue jobs.
The readiness signal precedes the synchronous guest call, so cancellation
may race completion. This verifies discarding a job and recovering in
another instance. It does not demonstrate interruption at a specific
guest instruction. The 2 MiB cap limits individual transfers. Budget
concurrent jobs separately.
