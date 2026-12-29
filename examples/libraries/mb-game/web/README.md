# Browser playhouse

The shared shell runs a trusted, import-free Memobits state library in a
dedicated Worker. The game owns rules, the clock, input interpretation,
snapshot validation and frame construction. The browser owns scheduling,
input collection, drawing, optional local saves and sound. The existing Core
and isolated event host remain separate.

## Build and open

From the repository root, with a matching compiler and SDK:

```sh
python3 examples/libraries/mb-game/tools/build.py --bin target/debug examples/games/mini-market /tmp/market-site
python3 -m http.server 8000 --bind 127.0.0.1 --directory /tmp/market-site
```

Open [the local site](http://127.0.0.1:8000/). The destination must be fresh.
Use `--bin` with a packaged compiler directory containing its matching
`share/memobits/web` SDK, or the checkout's canonical `target/debug` or
`target/release`. Build the compiler first using the repository workflow.
Serve over HTTP or HTTPS so module Workers and bundled assets can load.
No external services or fonts are required.

## Configuration and controls

The project supplies `game.json` with version 1, id, title, description,
objective, action, seed, renderer (`iso` or `gl`) and grants. The matching
`draw.iso` or `draw.gl` grant is required. Optional `input`, `storage` and
`sound` grants enable their respective shell capabilities. Unknown,
duplicate or incompatible grants are rejected. An optional `controls` array
selects from `jump`, `place`, `interact` and `zoom`. Omitting it shows all
four. Movement, start and restart remain available with the input grant.
For WebGL scenes, optional `ground` is `grass` (default) or `island`.
The island appearance draws water beneath the game's authored tile meshes.

Use WASD or arrow keys to move, E to interact, Space to jump, B to place,
Enter to start, R to restart and minus/plus to zoom. Touch devices show
equivalent directional and action buttons. The sidebar provides start,
restart, pause/resume, save/load and the scene bar provides zoom. Settings
enable local synthesized sound only after a user gesture. The game may omit
unsupported actions from its controls list.

The Worker receives up to four fixed 1/60-second ticks per turn, normally
two. The shell discards excess elapsed time after stalls and pauses when the
tab becomes hidden. It does not run a background simulation. Graphics render
only changed packets. WebGL 2 is required for `gl`; context loss stops the
scene and the reload button recreates it. There is no automatic renderer
fallback. Invalid frames, unavailable graphics and Worker failures stop play
with a visible diagnostic.

## Persistence and diagnostics

Save stores up to 64 KiB of guest words in origin-local `localStorage` under
`memobits-playhouse:v1:<id>`. Browser storage may be denied or cleared.
Load checks the outer representation and opens a separate Worker candidate.
The guest's `load_ok` must return 1 before the active session is replaced.
Invalid saves leave the current game intact. Saves are explicit and there is
one slot per game id.

The document body exposes passive `data-*` attributes for browser tests.
`stage`, `tick`, `score`, `carried`, `items` and `zoom` reflect the latest
guest frame. `draws` and `handles` come from renderer statistics. `latency`
is the last update plus frame-query duration in milliseconds. `transferred`
counts frame bytes received, `pages`, `bytes-read` and `bytes-written`
come from the active SDK session, and `save-bytes` records the last save
payload size. These attributes are observations and cannot control the game.

See [rendering.md](rendering.md) for the frame format, asset limits and
renderer cleanup contract. The builder copies the bundled art and matching
Worker SDK alongside the site. The browser fetches only fixed local paths.

The shell validates the complete frame packet before publishing a restored
candidate. A shared abort signal terminates both active and candidate Workers
on page exit or fatal failure. A rejected candidate is closed independently.
The renderer's exported `validateFrame(words)` checks the header, item count,
zoom, asset IDs and extents. WebGL close unbinds the current program before
releasing its resources.

Renderer statistics include `draws` (completed packets) and `calls` (a subset
of Canvas path fills and sprite draws, excluding background and decorative
fillRect calls, or WebGL draw commands). These are command counts,
not GPU completion timings. Frame byte counts are cumulative for the page.
