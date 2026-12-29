# Cedarstead Colony

Guide a woodland settlement from a surveyor's point of view. Crews gather
renewable timber and stone, carry them back to the central depot and navigate
around rocks and cottages. Build twelve cottages before the four-minute clock
expires. Four and eight cottages open larger square rings of land.

## Play locally

From the repository root, using the matching `mb` and Web SDK, run

```sh
mb test --project examples/games/colony/project.toml
mb run --project examples/games/colony/project.toml
python3 examples/libraries/mb-game/tools/build.py --bin target/debug examples/games/colony /tmp/cedarstead-site
python3 -m http.server 8080 --bind 127.0.0.1 --directory /tmp/cedarstead-site
```

The site output directory must be fresh. Open the loopback URL. Enter starts,
WASD or the arrow keys move the surveyor, B builds on clear grass, and +/−
changes zoom. R restarts. The playhouse supports touch, pause, save and load.
The highlighted tile is the surveyor's current cell. A cottage costs four
timber and three stone. The supply counter shows their combined stock, and
the score shows cottages built. If a build fails, try another clear tile or
wait for deliveries. A surveyor may stand on a resource tile but cannot build
there. A build also fails if a crew occupies the tile or would lose its route
to the depot.

## Simulation

The 32 × 32 seeded map has grass, renewable timber, renewable stone and
impassable rocks. Three breadth-first distance fields guide crews to the
nearest resource and back to the depot. Equal-length routes use a stable
crew-specific order. Crews alternate between timber and stone by identity,
with gathering and unloading delays. Buildings block routes. Expansion and
building refresh the fields. The default has 72 crews. A seed whose high two
bits are 01 or 10 selects 12 or 36 crews respectively. The lower 30 bits
select the terrain, so the same terrain can be compared at each scale.

The view projects a bounded area around the surveyor and culls off-screen
sprites. At most nine crews per cell are drawn to keep the settlement legible.
The host renders a maximum of 256 items per frame. The simulation retains all
crews, including those outside the view. Saving records buildings, crew
positions, cargo, delays and counters. Loading regenerates terrain and
validates the snapshot before rebuilding the distance fields. The game uses
a typed Core session in a Worker and has no network dependency.

## Verification

```sh
mb test --project examples/games/colony/project.toml
mb build --core --project examples/games/colony/project.toml --output /tmp/cedarstead-replay.wasm
mb run /tmp/cedarstead-replay.wasm
mb build --lib --core --session --project examples/games/colony/project.toml --output /tmp/cedarstead-state.wasm
python3 examples/games/colony/tests/measure.py --mb "$(command -v mb)"
node examples/games/colony/tests/browser.cjs http://127.0.0.1:8080
```

The standalone replay returns `i32(42)` after a pilot uses the normal input
API to build twelve cottages. The tests cover replay determinism, restoration,
blocked construction, invalid input and saves, expansion, timeout and restart.
The browser test checks construction, scale, pause, save, restart and restore
in Chromium. It varies the seed in the test harness. Playwright must be
available to Node. CLI measurements include compilation and execution.
Browser measurements report host counters over a two-second interval. The
distance-field rebuild on construction and the frame projection loops are
likely hotspots. The measurements depend on the machine and browser.

## Historical measured example

In an earlier local Linux run with the release compiler, three complete source
replays took 52.42–55.01 ms (12 crews), 47.77–49.42 ms (36 crews), and
48.48–49.26 ms (72 crews). These include process startup and compilation.
The Chromium sample ran for two seconds per tier after the first cottage.
The browser reported 56, 54 and 55 additional draws respectively, with
roughly 0.53, 0.55 and 0.60 MB of cumulative frame transfers at the end.
The large view reached the 256-item limit. The projection reserves one
slot for the surveyor and may omit later sprites when the limit is reached.
These are single local browser samples and do not establish a performance
guarantee.

A full keyboard-driven Chromium victory check is also available.

```sh
node examples/games/colony/tests/victory.cjs http://127.0.0.1:8080
```

The Chromium replay exercises the keyboard controls through a twelve-cottage victory.

Open http://127.0.0.1:8080/ while the local server is running.
