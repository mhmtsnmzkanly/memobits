# Boids flocking simulation

An interactive boids simulation for the `[host.cli]` host. Twelve
boids move on a 40 x 16 integer grid whose edges wrap around. Each step, every
boid steers by three classic rules computed from the other boids:

- separation: step away from boids closer than 3 cells,
- alignment: move toward the average velocity of neighbors within 8 cells,
- cohesion: move toward the average position of those neighbors.

Velocity components are clamped to [-2, 2]. All arithmetic is integer, so the
simulation is deterministic and easy to check.

- [src/boids.mb](src/boids.mb): the `Vector2`, `Boid` and `Flock` types (a
  `Flock` owns its `List<Boid>` together with the grid `width` and `height`),
  the flock builder `new_flock`, the rules (`compute_separation`, `next_velocity`), and
  the two-phase `update_boids` step (all velocities are computed from the old
  positions, then written back). It also holds the `test fn` checks.
- [src/main.mb](src/main.mb): the terminal loop. It draws the grid with `*` for
  each boid, prompts for a step count, and stops cleanly at end of input.

Controls:

- press enter to advance one step,
- type a number (for example `10`) to advance that many steps, capped at 200 even for long digit strings,
- type `q` to quit, or end input (EOF) to stop.

Behavior notes and current limits:

- The flock is a fixed list of twelve boids built by `new_flock`. There is no
  random seed, so every run starts from the same positions.
- Positions wrap at the grid edges, but distances are measured on the plane.
  Boids on opposite edges do not flock with each other.
- `update_boids` takes the whole `Flock` by `share` and forwards it to the
  `borrow` helpers (`next_velocity`, `advance`), so the grid size travels with
  the flock instead of living in global constants.

Run from the repository root:

```sh
printf '\n5\nq\n' | cargo run -p memobits-cli -- run --project examples/apps/boids/project.toml --allow console
cargo run -p memobits-cli -- build --core --project examples/apps/boids/project.toml
cargo run -p memobits-cli -- run examples/apps/boids/target/cli/boids.wasm --allow console < steps.txt
```

Run the standalone Wasm artifact with `--allow console` to grant console access.

## Tests

`test fn` items in `src/boids.mb` cover the separation force between two close
boids, the wrap of a boid that leaves the right edge and crosses the top edge,
a smaller grid and a 60-step run that keeps all twelve boids inside the grid.
The input test checks saturation even after ten digits.

```sh
cargo run -p memobits-cli -- test --project examples/apps/boids/project.toml --allow console
```

The report ends with:

```text
test result: ok. 5 passed; 0 failed; 0 filtered out
```

## Expected output

With no input (standard input at EOF), the program draws the initial flock,
prompts once, and stops cleanly:

```text
+----------------------------------------+
|*                                       |
|                                        |
|                              *         |
|         *                              |
|                            *           |
|       *                                |
|                                        |
|                                     *  |
|                *                       |
|                                   *    |
|              *                         |
|                                        |
|                                        |
|                       *                |
|  *                                     |
|                     *                  |
+----------------------------------------+
Steps (or press enter for 1 step): 
Input ended.
Generations simulated: 0
Result: i32(0)
```
