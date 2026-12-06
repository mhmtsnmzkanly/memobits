# Q-learning agent in a key-door-bridge world

An interactive tabular Q-learning agent for the `[host] profile = "cli"` host.
The agent learns on an 8 x 8 grid to take the key, open the locked door,
collect the plank, cross the river, and reach the treasure. The map is
deterministic and training uses a fixed xorshift32 seed, so every run produces
the same Q-table and the same output.

Map legend: `A` agent, `.` empty, `#` wall, `K` key, `D` locked door, `~` river,
`=` plank, `$` treasure. The agent starts at the top-left cell.

- [src/env.mb](src/env.mb): the `Tile` enum, the `AgentState` struct, the fixed
  `array<Tile, 64>` map built with `let`-style element writes, `tile_code`
  (enums have no `==`, so tests compare numeric codes), and `env_step`, which
  returns a `(reward, done)` tuple.
- [src/qlearning.mb](src/qlearning.mb): the `QTable` struct with a fixed
  `array<f64, 1024>` (256 states x 4 actions), epsilon-greedy selection,
  Q-updates through `share` parameters, training, and a greedy `Rollout`.
- [src/prng.mb](src/prng.mb): the same `Xorshift32` generator used by `xor-mlp`.
- [src/main.mb](src/main.mb): the terminal loop with `read_scalar`,
  `write_scalar`, and a hand-written decimal writer.

Rules: each move costs -1. Walls, the river without a plank, and the locked
door without a key block the move, costing -2 and leaving the agent in place.
The first pickup of the key or the plank adds +10. Reaching the treasure pays
+100 and ends the episode. An episode stops after 100 steps.

Commands (one per line):

- `train N`: run N training episodes, then report the greedy policy.
- `watch`: print the map, the greedy path as `U`/`D`/`L`/`R` letters, and a summary.
- `reset`: clear the Q-table.
- `quit`: stop the program.

End of input (EOF) ends the program cleanly with `Result: i32(0)`.

Run from the repository root. Input is read from standard input:

```sh
printf 'train 300\nwatch\nquit\n' | cargo run -p memobits-cli -- run --project examples/apps/rl-tool-agent/project.toml
cargo run -p memobits-cli -- build --project examples/apps/rl-tool-agent/project.toml
printf 'train 300\nwatch\nquit\n' | cargo run -p memobits-cli -- run examples/apps/rl-tool-agent/target/memobits/app.wasm --project examples/apps/rl-tool-agent/project.toml
```

Because the program is interactive, the standalone Wasm artifact also needs the
project manifest for its CLI host imports (as `text-io` and `hangman` do).

## Tests

`test fn` items cover the fixed map tiles, the river blocking movement without
a plank, an untrained greedy policy failing to reach the treasure, and a trained
agent collecting the key and plank and reaching the treasure with a +100 reward.

```sh
cargo run -p memobits-cli -- test --project examples/apps/rl-tool-agent/project.toml
```

The report ends with:

```text
test result: ok. 4 passed; 0 failed; 0 filtered out
```

## Expected output

With no input (standard input at EOF), the program prints its banner, prompts
once, and stops cleanly:

```text
Key-door-bridge Q-learning agent.
Commands: train N, watch, reset, quit
rl> 
Input ended.
Result: i32(0)
```
