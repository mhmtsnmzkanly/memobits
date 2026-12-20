# Enums project

The round-robin test puts jobs into a Core Queue and grants one state
transition per turn. Each job takes four turns. A seven-turn budget leaves
one of two jobs unfinished. The binding `let Some(job) := jobs.dequeue() else { break; };` stops early
when the queue empties. The result is a pair of counts.

`src/main.mb` declares a
`Shape` enum and a `Job` state-machine enum and inspects them with `match`.

It demonstrates:

- unit and payload variants (`Shape::Empty`, `Shape::Circle(r)`,
  `Job::Running(n)`) and an alias of an enum type (`type Figure = Shape;`,
  then `Figure::Rect(2.0, 4.0)`);
- `match` as an expression: every arm yields the same type (`f64` in `area`,
  `i32` in `corners`), an arm is `Pattern => expr,` or `Pattern => { block }`
  (the comma after a block is optional), `_` ignores one payload slot and a
  bare `_` arm matches every remaining variant (`total`);
- exhaustiveness: every variant must be matched or a `_` arm must exist;
- ownership: matching an owned enum consumes it and each bound payload is an
  owned local, so `advance(self) -> Self` builds the next state in each arm and
  the loop writes `job = job.advance();`;
- borrowing matches (B3): a scrutinee that cannot be moved is matched in place.
  `is_wide(s: borrow Shape)` matches its reference parameter, and
  `count_corners` matches `tiles[i]` in a loop, an element of a `borrow` array.
  Nothing is consumed, so the array stays whole and the same element can be
  matched again; primitive payloads are copied, aggregate payloads would be
  read-only borrows (writing through a match is not allowed).

Patterns can nest up to the syntax limit of 256 levels. See the guide’s
`nested_patterns` check for `Link::Direct(Spot::At(x, y))`.

The expected type in `var job: Job = Waiting;` selects the unit variant.
Payload-free enums support equality. Use `match` to inspect payloads.
The [guide](../../guide/src/enums_outcomes.mb) also covers guards, or-patterns
and `name @ pattern` bindings. See the [Component example](../component/README.md)
for the separate rules on types that can cross an application boundary.

```sh
cargo run -p memobits-cli -- run --project examples/topics/enums/project.toml
cargo run -p memobits-cli -- build --core --project examples/topics/enums/project.toml
cargo run -p memobits-cli -- run examples/topics/enums/target/cli/enums-demo.wasm
```

## Tests

`test fn` items check this project. `mb test` runs each one in a fresh instance; `mb build` and `mb run` leave them out of the artifact.

```sh
cargo run -p memobits-cli -- test --project examples/topics/enums/project.toml
```

The report ends with this summary line (checked by `crates/memobits-cli/tests/examples_documented.rs`):

```text
test result: ok. 3 passed; 0 failed; 0 filtered out
```

## Expected output

Source and standalone Wasm runs print exactly the following on stdout, with empty stderr (this is checked by `crates/memobits-cli/tests/examples_documented.rs`).

```text
Result: Ok(i32(1094300))
```

The `Ok` value is 300 + 4000 + 0 + 1090000. The rectangle `2 x 4` has area 8 and the circle
of radius 2 has area `4 * f64::PI`, between 12.56 and 12.57. Thus `shapes`
is `corners(Shape::Rect(..))`, 4. The job starts `Waiting`, runs `Running(1)`,
`Running(2)`, `Running(3)`, then the fourth step finishes it with
`Finished(3 * 100)` and the fifth step keeps it finished, so `total(job)` is
300. `corners(Shape::Empty)` is 0.
The `tiles` array holds `Rect(3, 2)`, `Empty`, `Circle(1)` and `Rect(1, 5)`, so
`count_corners` adds 4 + 0 + 1 + 4 = 9 and `is_wide(tiles[0].borrow())` is
true (3 > 2) and adds 100, giving `borrowed = 109`, which contributes
`109 * 10000 = 1090000`.
