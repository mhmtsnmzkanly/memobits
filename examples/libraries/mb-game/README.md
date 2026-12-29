# mb-game

A portable Memobits simulation and presentation-data library. It has no browser,
filesystem, graphics, audio, or clock imports. A consumer owns a `World` and
advances it once per fixed tick. The host schedules ticks and owns rendering,
audio and durable storage. The same simulation can run in a CLI or in a Web
session.

## Use

Declare the local dependency in a consumer's project.toml, adjusting the path
relative to that manifest.

```toml
[dependencies.game]
type = "source"
path = "../../libraries/mb-game"
import = []
memory = "internal"
```

Import types with `use game::{World, Spawn, Vec3, Action, FrameInfo};`.
Call functions through `game::`. A World owns lists and can be nested inside a
session state. It must be passed with `.borrow()` for queries and `.share()`
for updates. The session exports use their own typed state, and use
`save_words` and `restore_words` to transfer snapshots.

```mb
use game;
use game::{Spawn, Vec3, FrameInfo};

fn example() -> u32 {
    var w := game::world(42);
    let player := game::spawn(w.share(), Spawn {
        kind: 1, asset: 1,
        position: Vec3 { x: 0, y: 200, z: 0 },
        half: Vec3 { x: 200, y: 200, z: 200 },
    });
    game::step(w.share(), game::action_from_bits(2));
    let packet := game::frame_words(w.borrow(), game::camera_iso(960, 600, 40),
        FrameInfo { stage: 1, tick: w.tick(), score: w.score(), target: 1,
            remaining: 600, carried: 0, effect: 0, zoom: 100, player: player });
    packet.len()
}
```

Run the library checks from the repository root with
`mb test --project examples/libraries/mb-game/project.toml`. Tests cover lifecycle,
invalid input, collision, jumping, collection, deterministic replay,
transactional restore, projection, ordering and frame encoding.

## Simulation API

Coordinates are signed integers in thousandths of a world unit. Y points up,
X and Z form the ground plane. Positions are bounded to ±100000 and box
half-extents to 1..10000. The entity limit is 256. IDs start at 1 and are never
reused during a world's lifetime, including across scenes. A failed spawn
returns 0. Entities have an asset number supplied by the consumer.

| Function | Contract |
| --- | --- |
| `world(seed: u32) -> World` | Create an empty seeded world. |
| `spawn(w: share World, spec: Spawn) -> u32` | Add a validated entity. |
| `despawn(w: share World, id: u32) -> bool` | Remove an entity if present. |
| `entity(w: borrow World, id: u32) -> Entity?` | Return a detached entity value. |
| `step(w: share World, input: Action) -> bool` | Advance one 1/60-second tick. Reject invalid axes before mutation. |
| `begin_scene(w: share World, scene: u32)` | Clear entities, retain score and seed, emit a scene event. |
| `set_gravity(w: share World, enabled: bool)` | Enable vertical motion and jumping for players. |
| `take_events(w: share World) -> List<GameEvent>` | Transfer and clear queued events. |
| `action_from_bits(bits: u32) -> Action` | Decode movement and interaction controls. |

`World` exposes `tick()`, `scene()`, `score()`, `count()` and
`dropped_events()`. Entity kinds are 1 player, 2 NPC, 3 solid, 4 collectible,
5 decoration, 6 goal, 7 platform. Solids and platforms block swept,
axis-separated AABB movement. Players move 120 units per tick on a cardinal
axis and 84 per axis diagonally. NPC directions change on seeded 12-tick
intervals. Gravity uses bounded vertical velocity. Interaction collects
nearby collectibles and increments the score, or emits an interaction event
for an NPC or goal. Reach is a three-dimensional distance of 1500 units
between entity centers. Placement adds a visible crate (asset 8) ahead of the
player when its actual box clears solids, platforms, players and NPCs. Downward motion
lands exactly on the ground or the highest crossed supporting surface.
Consumers define objectives, timing, scene transitions and victory.

Action bits 1 and 2 move left and right, 4 and 8 move toward negative and
positive Z, 16 interacts, 32 jumps, and 64 places. Opposing directions cancel.
The caller handles edge-triggered actions across multiple ticks. The game
shell may reserve other bits for pause, restart, start or zoom.

Events contain `kind`, `entity` and `value`. Kinds are 1 spawn (value kind),
2 despawn, 3 scene change (value scene), 4 collection (value score),
5 interaction (value kind), and 6 jump. The queue holds 128 events. Excess
events increment the saturating dropped-event counter.

## Cameras and rendering

`camera_iso(width, height, scale)` creates an isometric camera centered on
the origin. `camera_follow_iso(center, width, height, scale)` follows a
position. Scale is pixels per world unit. `camera_perspective(position,
right, up, forward, width, height, scale)` uses a basis scaled by 1000 and a
focal length in pixels. Basis vectors must be near unit length and mutually
orthogonal. Perspective points closer than 100 units are rejected. Viewport
dimensions are limited to 16384 and scale to 4096.

`project_iso` and `project_perspective` accept borrowed camera and position
values and return an optional `Projection` with pixel coordinates and depth.
`draw_list(w: borrow World, camera: Camera) -> List<DrawItem>` returns
conservatively culled items in stable far-to-near order. Perspective culling
tests the bounding box against the view frustum, including near-plane crossings.
For centers behind the near plane, the screen projection denominator is
clamped to 100. The stored signed depth remains the actual depth for sorting. Each item contains
world position, half-extents, asset, animation frame and screen position.
A renderer maps asset IDs to its own resources and manages their lifetime.
Animation frames advance every six ticks in a four-frame cycle.

`frame_words(w: borrow World, camera: Camera, info: FrameInfo) -> List<u32>`
encodes the shared presentation packet. The first 16 words are format 1,
stage, tick, score, target, remaining ticks, carried, effect, zoom, camera
X/Y/Z, player X/Y/Z, and item count. Each item then has 10 words containing
asset, X/Y/Z, half-X/Y/Z, animation frame, screen X and screen Y. Signed
coordinates are carried as their 32-bit two's-complement bit patterns.
A missing player has zero coordinates.

## Snapshots

`save_words(w: borrow World) -> List<u32>` includes the seed, tick, ID
allocator, scene, score, gravity, entities and queued events.
`restore_words(w: share World, words: borrow List<u32>) -> bool` validates
the complete packet before replacing the world. Malformed data leaves the
original state unchanged. The equivalent `save` and `restore` functions use
signed words. The format is versioned and bounded, and is not authenticated.
The host is responsible for persistence and handling storage errors.

## Browser shell contract

See the [shell and controls](web/README.md) and [renderer contract](web/rendering.md).
Each application exports the following names in its project manifest. The
trusted shell uses the state Worker SDK. The `digest` export is available to
callers and tests and is not invoked by the shell. State arguments are
supplied by the SDK as shown in the application source.

| Export | Memobits arguments | Result |
| --- | --- | --- |
| `start` | seed: u32 | State |
| `update` | bits: u32, frames: u32, share State | u32 effect |
| `frame` | borrow State | List<u32> version 1 packet |
| `save` | borrow State | List<u32> snapshot |
| `load` | words: List<u32> | State |
| `load_ok` | borrow State | u32, 1 on acceptance |
| `digest` | borrow State | u32 |
| `dispose` | State | u32 |

The shell supplies at most four ticks per update. Bits 1/2/4/8 move,
16 interacts, 32 jumps and 64 places. Shell bits 128/256 restart and start,
and 512/1024 zoom. Stage 0 is ready, 1 playing, 2 completed and 3 ended.
The frame version is checked before presentation. Snapshot versions and
scene invariants are checked by each application. Browser storage holds one
explicit save per game id, up to 64 KiB of words. There is no automatic
snapshot migration. Invalid saves leave the active session intact.
