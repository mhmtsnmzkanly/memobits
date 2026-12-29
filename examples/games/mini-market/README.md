# Marigold Market

A harvest delivery game set in a small village. Gather three oranges with E,
bring the delivery crate to the keeper, and complete the order before the
market closes after 60 seconds. Each fruit earns two credits, setting out the
crate earns four, and completing the order brings the total to 40.

## Play locally

From the repository root, with the matching `mb` and Web SDK built:

```sh
mb test --project examples/games/mini-market/project.toml
mb run --project examples/games/mini-market/project.toml
python3 examples/libraries/mb-game/tools/build.py --bin target/debug examples/games/mini-market /tmp/marigold-site
python3 -m http.server 8000 --bind 127.0.0.1 --directory /tmp/marigold-site
```

Open `http://127.0.0.1:8000`. The output directory must be fresh. The builder
produces a self-contained site with a typed Wasm session and local assets.
Use WASD or the arrow keys to move, E to interact, B to place the crate,
and +/− to zoom. Enter starts, R restarts, and the playhouse provides pause,
save and load controls. The on-screen controls also support touch.

## Walkthrough

Starting at the center, move up about 20 ticks and press E. Move right about
20 ticks and press E, then down about 20 ticks and press E. Move left about
20 ticks and down about 24 ticks. Press B near the keeper, release it, then
press E to deliver. Movement is 120 world units per tick on a cardinal axis.
The keeper stands in front of the striped stall. Fruit and the keeper require
three-dimensional proximity. The crate is placed at the designated spot
beside the keeper once all three fruit have been collected.

## Verification and implementation

The `main` entry executes the complete delivery replay and returns 42 on
success. Tests cover deterministic replay, snapshot round trips, rejected
snapshots, invalid frame counts, loss, restart and placement prerequisites.
The session exports typed start/update/frame/save/load/load_ok/digest/dispose
operations. The world snapshot and the market's counters are stored together.
Loading checks the packet version, counters, player, world tick, entity count,
fruit identities and crate identity before accepting the candidate. It also
checks every saved entity against the scene definition. The roaming villager
uses the engine NPC behavior while the keeper remains stationary. Save version
2 adds the villager and changes the crate ID. Version 1 saves are rejected;
restart to create a new save.

The shared engine handles movement, collision, interaction and projection.
The browser renders the bundled original sprites and schedules fixed ticks.
The market's finite village is bounded by its playable coordinates. Browser
storage is local to the current origin and can be cleared by the browser.

## Chromium replay

With the built site served on loopback and Playwright available, run

```sh
node examples/games/mini-market/tests/browser.cjs http://127.0.0.1:8000
```

The test drives the harvest route, completes the order, saves, restarts and
restores the victory state.
