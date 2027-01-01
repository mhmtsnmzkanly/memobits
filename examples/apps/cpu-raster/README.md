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

## Regatta

Open the Regatta link after running the same build and local server.
Drag across the canvas to orbit the camera, scroll to change camera
distance, or use the labeled sliders. Orbit starts continuous rotation.
The second scene uses a separate growable Core library. The original
320 × 200 project's fixed heap, exports and CLI remain unchanged.

```sh
mb test --project regatta/project.toml
mb check --lib --project regatta/project.toml
bash build.sh
node verify-regatta.cjs
```

[Regatta](regatta/src/main.mb) reads the [sloop](regatta/sloop.obj)
from embedded bytes on each frame. The OBJ subset accepts LF-terminated
lines with single spaces and no comments or empty lines. Use integer
vertices `v x y z` with each component from -128 to 128, up to 128
vertices, triangles `f a b c` with positive one-based indices into
preceding vertices, and numeric `usemtl n` from 1 through 4.
There is no external material file, UV parser or arbitrary upload.
This original fixture uses 84 vertices and 100 triangles. Rebuild after
editing it. Only trusted fixtures should be used. Invalid data fails a
guest assertion and requires a fresh session.

Call `start(0)` for 640 × 480 or `start(1)` for 1280 × 720.
Call `frame(turn, distance, state)` with an unsigned turn modulo 256 and
distance 32 through 400. The state contains one packed RGBA8 plane
followed by a reciprocal-depth plane. Invalid distance or length
returns the state unchanged. Vertex positions rotate into camera space.
Triangles are clipped at camera depth 32 before perspective projection.
A viewport-clamped bounding box limits raster work. Interpolation uses
reciprocal depth for visibility and perspective-correct object-space
coordinates for a repeating 4 × 4 weave texture. A two-sided directional
light shades each face. The sky and sea are screen-space backgrounds.
The trusted browser demo uses little-endian typed arrays on the page
thread. Regatta does not export PNGs.

The verification script compares full frame hashes in Node and Chromium,
checks repeatability after near-plane crossings and exercises camera
controls and resolution changes. It prints Node medians from 24 calls
after three warmups at turn 27 and distance 205. That interval includes
OBJ parsing and drawing, excluding pixel transfer and display. Stable
linear memory capacity across the replay does not measure live bytes.
Browser timing includes the synchronous library step only. Both browser
checks accept a screenshot path as the first argument.
