# Interactive Snake

A turn-based Snake game on a fixed 8x6 board, played over standard input and
output. The snake starts at `(3, 3)` moving right with food at `(6, 3)`. Each
turn reads one key:

- `w`, `a`, `s`, `d` steer up, left, down, right. A request that reverses the
  current direction is ignored.
- `q` quits.
- End of input (EOF) stops the program cleanly.

Hitting a wall or the snake's own body ends the game. Eating food grows the
snake by one segment and adds one point; food then respawns on a free cell.

The project is split into two modules:

- [src/snake.mb](src/snake.mb): `Point`, `Direction`, `SnakeGame`, `new_game`,
  `step_snake`, collision helpers, and the `test fn` checks.
- [src/main.mb](src/main.mb): the stdin/stdout loop, board rendering, and EOF
  handling through the `memobits:console` host imports.

The body is a `List<Point>` ordered from tail (element 0) to head (last
element). `List` has no front removal and `swap` cannot take two dynamic indices
of one list, so a non-eating move rebuilds the body with `pop` and `push`.

Input and output use `[host] profile = "cli"` with `read_scalar` and
`write_scalar` from `memobits:console`. Messages are written byte by byte, so
they must stay ASCII.

Run from the repository root. Feed keys on standard input, for example:

```sh
printf 'd\nd\nd\nq\n' | cargo run -p memobits-cli -- run --project examples/games/snake/project.toml
cargo run -p memobits-cli -- build --project examples/games/snake/project.toml
cargo run -p memobits-cli -- run examples/games/snake/target/memobits/app.wasm --project examples/games/snake/project.toml < /dev/null
```

The standalone Wasm artifact needs the same project manifest so the host
profile applies.

## Tests

`test fn` items cover growth with food (length, score, respawn off the body)
and self-collision (a U-shaped body whose head runs into its own tail).

```sh
cargo run -p memobits-cli -- test --project examples/games/snake/project.toml
```

The report ends with:

```text
test result: ok. 2 passed; 0 failed; 0 filtered out
```

## Expected output

With no input (EOF on the first read), source and standalone Wasm runs print
exactly the following on stdout, with empty stderr. The prompt line ends with a
trailing space.

```text
Snake: steer with w/a/s/d, q quits.
........
........
........
.oo@..*.
........
........
Direction (w/a/s/d): 
Input closed.
Score: 0
Result: i32(0)
```
