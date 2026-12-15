# generic-scheduler

A two-worker build scheduler written as a discrete-event simulation over small
generic containers. Seven jobs wait in a priority queue; each free worker takes
the most urgent job, and a second queue of completion events advances the clock.
The run ends with wait statistics computed by generic higher-order helpers.

- [src/heap.mb](src/heap.mb): the `Ranked` interface and a binary min-heap
  `Heap<T> where T: Ranked`. Its elements may own heap strings; `exchange`
  moves two elements out and back in, so sifting works for every element type.
- [src/algo.mb](src/algo.mb): `fold<T, A>`, `map<T, U>` and `count_where<T>`
  taking function values, and a stable insertion `sort_by_rank<T>`.
- [src/ring.mb](src/ring.mb): `Ring<T, const N: u32>`, a fixed-capacity ring
  buffer over `array<T, N>` (the capacity is part of the type), and a `mean`
  over `Ring<i64, N>`.
- [src/main.mb](src/main.mb): the scheduler. `Heap<Job>` orders ready jobs by
  priority then submission order, `Heap<Finish>` orders completion events by
  time then worker, and a `Finish` event owns its `Job` until the event is
  destructured. `Ring<i64, 3>` keeps the last three durations.

The same generic code runs at several instantiations: `Heap<Job>`,
`Heap<Finish>` and test heaps of plain and string-owning elements;
`Ring<i64, 3>`, `Ring<bool, 2>` and `Ring<u32, 4>`; `map` from `i64` to `u32`
and from `u32` to `bool`.

Notes:

- The `Ranked` bound is declared on the type (`type Heap<T> where T: Ranked`),
  so each `Heap<Job>` uses the implementation visible where it is named, even a
  private one in `main.mb`.
- Every job is queued at `t=0`, so its wait is its start time.
- `swap(items[i], items[j])` on two dynamic indices of one list is rejected
  (BE005, they are not provably disjoint), which is why `exchange` uses
  `remove` and `insert`.

Run from the repository root:

```sh
cargo run -p memobits-cli -- run --project examples/apps/generic-scheduler/project.toml --allow console
cargo run -p memobits-cli -- build --project examples/apps/generic-scheduler/project.toml
cargo run -p memobits-cli -- run examples/apps/generic-scheduler/target/cli/generic-scheduler.wasm --allow console
```

## Tests

`test fn` items check this project. `mb test` runs each one in a fresh
instance; `mb build` and `mb run` leave them out of the artifact.

```sh
cargo run -p memobits-cli -- test --project examples/apps/generic-scheduler/project.toml --allow console
```

The report ends with this summary line (checked by
`crates/memobits-cli/tests/examples_documented.rs`):

```text
test result: ok. 9 passed; 0 failed; 0 filtered out
```

## Expected output

Source and standalone Wasm runs print exactly the following on stdout, with
empty stderr (this is checked by
`crates/memobits-cli/tests/examples_documented.rs`).

```text
queued 7 jobs on 2 workers
t=0 w0 start compile-core
t=0 w1 start test-unit
t=3 w1 done  test-unit
t=3 w1 start test-e2e
t=4 w0 done  compile-core
t=4 w0 start lint
t=5 w0 done  lint
t=5 w0 start package
t=7 w0 done  package
t=7 w0 start docs
t=8 w1 done  test-e2e
t=8 w1 start bench-nightly
t=9 w0 done  docs
t=11 w1 done  bench-nightly
makespan=11 total_wait=27 longest_wait=8 waited_4+=4
last wait in minutes=480
mean of last 3 durations=3
longest waits: bench-nightly(8) docs(7) package(5)
Result: Ok(i32(0))
```
