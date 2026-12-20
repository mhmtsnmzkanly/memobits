# Fixed-grid A* search

`Frontier(start)` opens just the starting cell. Its `lowest` method reads
the frontier through `borrow self`. The grid search owns the relaxation loop
and checks both coordinates with range membership before indexing.

The test suite compares every destination against a second implementation
using breadth-first search with a Core Queue. It repeats all 25 checks
after closing the gap. The FIFO search marks cells on enqueue, rejects
row wraparound and treats blocked destinations as unreachable. Both
algorithms assume unit edge costs. Only A* runs in the application.

Run from the repository root.

```sh
cargo run -p memobits-cli -- run --project examples/apps/astar/project.toml
cargo run -p memobits-cli -- build --core --project examples/apps/astar/project.toml
cargo run -p memobits-cli -- run examples/apps/astar/target/cli/astar-demo.wasm
```

`main` searches a wall with one gap. The only gap
in the wall is on the bottom row, so the shortest route takes four steps down,
four across, and four up. `main` returns that cost, or error code 1 if the
search finds no route. The `test fn` items check the cost of 12 and that
closing the gap leaves the goal cell open but unreachable.

[The search](src/grid.mb) uses four orthogonal neighbors on a 5 × 5 grid.
Each move costs one. It scans the fixed-size frontier for the lowest sum of
distance traveled and Manhattan distance to the goal. It returns an
`i32?` containing the optimal cost or `None` when the frontier is
exhausted or an endpoint is invalid. The example returns the cost only.

## Tests

`test fn` items check this project. `mb test` runs each one in a fresh instance; `mb build` and `mb run` leave them out of the artifact.

```sh
cargo run -p memobits-cli -- test --project examples/apps/astar/project.toml
```

The report ends with this summary line (checked by `crates/memobits-cli/tests/examples_documented.rs`):

```text
test result: ok. 4 passed; 0 failed; 0 filtered out
```

## Expected output

Source and standalone Wasm runs print exactly the following on stdout, with empty stderr (this is checked by `crates/memobits-cli/tests/examples_documented.rs`).

```text
Result: Ok(i32(12))
```
