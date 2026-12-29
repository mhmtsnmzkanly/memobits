# Browser rendering

The trusted browser shell imports `createRenderer(canvas, config)` from
`render.mjs`. Set `config.renderer` to `iso` for Canvas 2D or `gl` for
WebGL 2. The renderer returns a promise for an object with `draw(words,
seconds)`, `close()` and `stats()`. `seconds` is reserved for presentation
time; actor motion currently follows the frame number supplied by the game.
The shell should stop its animation loop before closing the renderer.

The canvas has a 960 × 600 backing size. CSS may scale its display size.
The renderer loads only the bundled `assets/` files next to the module, with
size limits and image dimension checks. The 3D path validates mesh indices,
coordinates and winding, uses bundled shader source, and batches instances by
asset. It uses the player position and zoom from the frame for its view.
Canvas 2D uses the guest's projected screen positions and preserves draw order
within each layer. Terrain assets 11, 14, 16 and 17 are drawn before raised
objects so their flat surfaces cannot cover actors and scenery. The ground
decoration, lighting, shadows and actor bob are presentation only.

## Frame and ownership

Pass a `Uint32Array` with the version 1 header and ten words per object.
The header fields are version, stage, tick, score, target, remaining ticks,
carried count, effect, zoom percent, camera XYZ, player XYZ and object count.
Each object contains asset ID, position XYZ, half extents XYZ, animation frame
and projected screen XY. Coordinates and screen positions are signed 32-bit
values carried as unsigned words. Positions and half extents use thousandths
of a world unit. The renderer accepts at most 256 objects and zoom 80–140.
Asset IDs 1–20 follow the art pack. The game owns the packet and may reuse it
after `draw` returns.

The guest owns gameplay. The shell owns scheduling and presentation. Rendering does not update game state,
perform collision checks or interpret input. Invalid packets and unavailable
graphics contexts raise errors. Closing releases bitmap and GL resources and
is idempotent. `stats()` reports draws, live resource handles and context-loss
state, plus the last WebGL batch count. On `webglcontextlost`, drawing raises
an error and `stats().lost` becomes true. Stop drawing, close the renderer,
and recreate it after the browser restores the context. A new canvas can also
be used to restart the renderer. No automatic switch to Canvas 2D occurs.

## Verification

With Playwright and its Chromium browser installed, run from the repository
root:

```sh
node examples/libraries/mb-game/tests/render.mjs
```

The loopback fixture exercises both renderers, invalid packets, cleanup and
WebGL context loss. Set `RENDER_SCREENSHOTS` to an existing directory to
capture the fixture scenes. WebGL 2 requires a supported browser and graphics
implementation. The test uses Chromium's software graphics backend.
