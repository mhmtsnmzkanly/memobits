# Beacon

A 320 × 200 CPU renderer written in Memobits. A lighthouse orbits in view
above a low-poly island. Drag the turn slider to pause and inspect a frame.
The sky, reflections, 3D projection, lighting and depth test run in the guest.
The browser copies one color plane to a canvas and starts a dedicated
[PNG Worker](../../data/png-tool/README.md) when you save a frame.

Run from this directory with the release CLI on PATH.

```sh
mb test
mb run
bash build.sh
node verify.cjs
python3 -m http.server 8090 --bind 127.0.0.1 --directory target/site
```

Open http://127.0.0.1:8090/. No network service is needed beyond serving the
local files. The build script uses the SDK and PNG sources in this checkout.
Verification requires Node, Playwright and Chromium. Pass a screenshot path
as the first argument to verify.cjs to capture turn 38. The CLI entry checks
the center of the tower and returns 42.

## Library

Build with `mb build --lib --core --output target/render.wasm`.
Use [the list adapter](../../../crates/memobits-runner/web/list-session.md)
as in [view.mjs](view.mjs). Call start once, then step frame with a u32
turn. Turns wrap at 256. Each frame consumes and returns the same 128,000
word list. Unexpected lengths are returned unchanged. Words 0 through 63,999
are packed RGBA8 on little-endian hosts, followed by 64,000 unsigned depth
values. The fixed guest heap has 16 pages. The complete memory includes
stack and static space. Close the session after use.

Projection uses integer orthographic coordinates. The edge functions support
either winding and clip the bounding box to the screen. Larger interpolated
depth wins, with the first face retained on ties. Shading uses a fixed
directional approximation. Geometry stays within the scene's arithmetic
bounds. This demo has no arbitrary mesh input, perspective or antialiasing.
The trusted renderer runs synchronously on the page.

The verifier hashes all 256 color planes in order in Node and checks page
stability. Frame timing excludes the snapshot and hash. The Chromium check
compares a fixed canvas hash with the inflated scanlines from a downloaded
PNG, then checks animation and seeking. The hashes pin the initial render.
The guest tests separately check clipping, interpolation and occlusion.

## Tests

```text
test result: ok. 3 passed; 0 failed; 0 filtered out
```

## Expected output

```text
Result: i32(42)
```
