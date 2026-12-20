# predator-prey

Deterministic 2D toroidal agent ecosystem simulation (16x10 grid with grass regrowth, grazing prey `o`, hunting predators `X`, and shared cells `@`).

Features exercised: `List<T>` (`insert`, `remove`, `push`), `Box<T>` (boxed config and recursive `HistoryChain`), `var fn() -> u32` mutable-capture PRNG closure and `borrow fn(borrow Agent) -> bool` predicate closures, `T ?! E` (`u32 ?! SimError`) with `is_ok`/`is_err`/`is_some`/`is_none`, payload enums (`GrassTile`), `const` direction arrays, `char as u32`, numeric suffixes, and CLI `write_str` with string interpolation.

Run from the repository root.

```sh
cargo run -p memobits-cli -- run --project examples/apps/predator-prey/project.toml --allow console
cargo run -p memobits-cli -- build --core --project examples/apps/predator-prey/project.toml
cargo run -p memobits-cli -- run examples/apps/predator-prey/target/cli/predator-prey.wasm --allow console
```

## Tests

`test fn` items check this project. `mb test` runs each one in a fresh instance; `mb build` and `mb run` leave them out of the artifact.

```sh
cargo run -p memobits-cli -- test --project examples/apps/predator-prey/project.toml --allow console
```

The report ends with this summary line (checked by `crates/memobits-cli/tests/examples_documented.rs`):

```text
test result: ok. 13 passed; 0 failed; 0 filtered out
```

## Expected output

Source and standalone Wasm runs print exactly the following on stdout, with empty stderr (this is checked by `crates/memobits-cli/tests/examples_documented.rs`).

```text
predator-prey ecosystem (16x10 torus)
tick= 0 prey=32 pred= 5 grass=120 births=0 hunted=0 starved=0
+----------------+
|,,,.,,,o,,,.,o,.|
|,,,X,o,.,,,.,,,.|
|,,,.,o,o,,o.X,,.|
|,,,.,o,oX,,.oo,.|
|,,,.,o,.o,,.,,,o|
|,,,oo,,.o,,.,,oo|
|,,,.,,,.,oo.o,o.|
|,,,.,,o.,,,.,,o.|
|o,,.,,o.,,,o,,o.|
|,,,.,oX.o,,.,o,.|
+----------------+
tick= 1 prey=28 pred= 5 grass= 92 births=0 hunted=4 starved=0
tick= 2 prey=27 pred= 5 grass=105 births=0 hunted=1 starved=0
tick= 3 prey=52 pred= 5 grass= 79 births=26 hunted=1 starved=0
tick= 4 prey=51 pred= 5 grass= 44 births=0 hunted=1 starved=0
tick= 5 prey=49 pred= 5 grass= 37 births=0 hunted=2 starved=0
tick= 6 prey=45 pred= 6 grass= 33 births=1 hunted=4 starved=0
tick= 7 prey=58 pred= 8 grass= 32 births=18 hunted=3 starved=0
tick= 8 prey=63 pred= 8 grass= 34 births=10 hunted=5 starved=0
+----------------+
|o..o.@,,.o.ooo.o|
|....,,.,..oo..,o|
|..o,,,,,..o.o.o.|
|.o.....,,o..o.oo|
|oo.o..o,Xo.XX.o.|
|.....o..X,,...o.|
|,.o..oo..,,,o,o.|
|,,,oo.,o.,.o,,.,|
|oooo.X,.o,..o...|
|o..o..@..,.o,..o|
+----------------+
tick= 9 prey=57 pred= 8 grass= 34 births=0 hunted=6 starved=0
tick=10 prey=65 pred= 9 grass= 30 births=11 hunted=2 starved=0
tick=11 prey=65 pred=12 grass= 19 births=9 hunted=6 starved=0
tick=12 prey=61 pred=14 grass= 17 births=7 hunted=9 starved=0
tick=13 prey=57 pred=15 grass= 18 births=6 hunted=7 starved=2
tick=14 prey=56 pred=18 grass= 18 births=10 hunted=8 starved=0
tick=15 prey=43 pred=21 grass= 26 births=6 hunted=15 starved=1
tick=16 prey=42 pred=21 grass= 34 births=5 hunted=6 starved=0
+----------------+
|o.,.o.X..,.,,,.o|
|,....,.X..oX,..,|
|XXoX,X.@.o..o.o.|
|.,.X....XoX....o|
|ooXX.Xo,,X..ooo.|
|oo..,.,,,,o.....|
|..o,o.o.o,..o.o.|
|...,...o,,.X.XX.|
|o...,...o,.,o.oo|
|o.X,Xo...,.,..o.|
+----------------+
tick=17 prey=38 pred=25 grass= 39 births=12 hunted=12 starved=0
tick=18 prey=30 pred=28 grass= 47 births=8 hunted=13 starved=0
tick=19 prey=20 pred=32 grass= 59 births=7 hunted=13 starved=0
tick=20 prey=18 pred=33 grass= 73 births=4 hunted=5 starved=0
tick=21 prey=17 pred=34 grass= 86 births=5 hunted=5 starved=0
tick=22 prey=11 pred=35 grass=101 births=2 hunted=7 starved=0
tick=23 prey=10 pred=35 grass=111 births=3 hunted=4 starved=0
tick=24 prey= 6 pred=35 grass=117 births=0 hunted=4 starved=0
+----------------+
|..,,,,,,.,,,X.,,|
|..@,,,,,X,,,,...|
|Xo,,X,,,,X,Xoo.,|
|X,XX,,XX,,,..,.X|
|,,,,,,,,,,,,X,XX|
|,,,,,,XX,.,.,X,,|
|,,,,XX,XX,o,,,X,|
|X,,,X,,,,..,X..,|
|.X,X,XX,,.o,,.X,|
|,,,,.,,,..X,,.,,|
+----------------+
summary: records=25 peak_prey=65 peak_pred=35 births=150 hunted=143 starved=3
Result: Ok(i32(0))
```
