# Sunpear Orchard

Explore a small island, gather five sunpears and interact with the eastern banner
before the two-minute tide clock expires. The raised terrace holds the third
fruit. Jump from its western approach to land on it.

## Play locally

From the repository root, with a matching `mb` build and a fresh output directory:

```sh
python3 examples/libraries/mb-game/tools/build.py --bin target/debug examples/games/garden /tmp/sunpear-site
python3 -m http.server 8080 --bind 127.0.0.1 --directory /tmp/sunpear-site
```

Open the loopback URL printed by the server. Press Enter to start. Move with
WASD or the arrow keys, press E near a fruit to gather it, and press Space to
jump. Press E at the banner after collecting all five. R restarts the run.
The playhouse also provides touch controls, zoom, pause, save and load.

## Route

Coordinates below use world units (X east, Z south). Start at (-11.2, 0), gather
at (-8, 0), then head southeast to (-4, 1.8). Move north to (-3, -1.6). Jump
east just before the terrace edge, around X = -2.2, and gather the elevated
fruit at (0, -1.6). Head southeast to (4, 1.6), then northeast to (8, 0).
Gather both fruit and interact with the banner at (10.6, 0).

The deterministic replay in `src/main.mb` follows these waypoints with the
same inputs used by the browser. It verifies the victory state and all five
collections. Jumping onto the terrace is necessary to reach its fruit.

## Verify

```sh
target/debug/mb test --project examples/games/garden/project.toml
target/debug/mb build --core --project examples/games/garden/project.toml --output /tmp/sunpear-replay.wasm
target/debug/mb run /tmp/sunpear-replay.wasm
target/debug/mb build --lib --core --session --project examples/games/garden/project.toml --output /tmp/sunpear-state.wasm
```

The standalone replay returns `i32(42)` on success. Tests cover the route,
repeatability, restart, jump, timeout, malformed saves and input rejection.
The browser session uses the shared trusted game host and the same portable
simulation. No external services or assets are required.

## Chromium replay

With the site served locally and Playwright available, run

```sh
BASE_URL=http://127.0.0.1:8080 node examples/games/garden/tests/browser.cjs
```

The test observes the frame packet in the test page to steer keyboard input.
It checks victory, all five collections, restart and saved-game restoration.
The observation hook is injected by Playwright and is absent from the site.

Open http://127.0.0.1:8080/ while the local server is running.
