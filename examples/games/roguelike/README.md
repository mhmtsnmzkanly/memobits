# Interactive roguelike

A console dungeon crawl on a fixed 10 x 10 map for the `[host] profile = "cli"`
host. The player `@` walks through a walled room, collects gold `$`, and must
avoid or survive monsters `M`. Walls are `#` and open floor is `.`.

- [src/dungeon.mb](src/dungeon.mb): the `Tile` enum, the `Player` and `Dungeon`
  structs, the fixed starting level, `move_player` (wall, gold and monster
  rules), `remaining_gold`, and the `test fn` items.
- [src/main.mb](src/main.mb): the `[host] profile = "cli"` front end. It renders
  the map and status line, reads one key per scalar from stdin, and returns the
  number of gold piles collected.

Keys: `w`, `a`, `s`, `d` move the player; `q` quits; end of input (EOF) stops the
session cleanly. Line breaks are skipped, so `dsw` on one line works the same as
three separate keys. Walking onto gold collects it. Walking onto a monster costs
one hit point and removes the monster. The session ends when all gold is
collected, when hit points reach zero (`You died.`), or on quit or EOF.

Engine notes: the level is built with `let`/`var` array literals and
`array<Tile, 100>` in a struct, because `const` arrays are rejected. The
movement rules take the whole `Dungeon` as `share`, which keeps the player
position and the tile changes in one place without a separate closure.

Run from the repository root:

```sh
cargo run -p memobits-cli -- run --project examples/games/roguelike/project.toml
printf 'dddd\nq\n' | cargo run -p memobits-cli -- run --project examples/games/roguelike/project.toml
cargo run -p memobits-cli -- build --project examples/games/roguelike/project.toml
cargo run -p memobits-cli -- run examples/games/roguelike/target/memobits/app.wasm --project examples/games/roguelike/project.toml < /dev/null
```

Because the program is interactive, the standalone Wasm artifact also needs the
project manifest for its CLI host imports (as `text-io` does).

## Tests

`test fn` items in `src/dungeon.mb` cover that walls block movement and leave
the player in place, that walking onto gold increments the gold counter and
clears the tile, and that a monster costs one hit point.

```sh
cargo run -p memobits-cli -- test --project examples/games/roguelike/project.toml
```

The report ends with:

```text
test result: ok. 3 passed; 0 failed; 0 filtered out
```

## Expected output

With no input (standard input at EOF), the game draws the starting map and
status line, prompts once, and stops cleanly:

```text
Roguelike: collect the gold and avoid the monsters (M).
##########
#@$......#
#........#
#........#
#...#...M#
#........#
#..M.....#
#........#
#.......$#
##########
HP: 3  Gold: 0
Move (w/a/s/d, q quits): 
Stopped.
Result: i32(0)
```
