# order-book

Price-time priority limit order book and matching engine using sorted `List<Order>` sides with `List::insert` / `List::remove`.

Supports `Limit`, `Market`, and `Ioc` orders, FIFO matching at maker price, in-place quantity reduction (`reduce_order` returning `OrderAck ?! BookError` while preserving time priority), order cancellation, L2 depth aggregation, closure-based fill/order predicates, and invariant verification.

Features exercised: `List::insert` / `List::remove`, `is_some` / `is_none` / `is_ok` / `is_err`, `T ?! E`, derived `Error` (`BookError`), closures (`borrow fn`), numeric suffixes (`0u32..`), string interpolation with `{frac:02}`, and `write_str`.

Run from the repository root.

```sh
cargo run -p memobits-cli -- run --project examples/apps/order-book/project.toml --allow console
cargo run -p memobits-cli -- build --core --project examples/apps/order-book/project.toml
cargo run -p memobits-cli -- run examples/apps/order-book/target/cli/order-book.wasm --allow console
```

## Tests

`test fn` items check this project. `mb test` runs each one in a fresh instance; `mb build` and `mb run` leave them out of the artifact.

```sh
cargo run -p memobits-cli -- test --project examples/apps/order-book/project.toml --allow console
```

The report ends with this summary line (checked by `crates/memobits-cli/tests/examples_documented.rs`):

```text
test result: ok. 12 passed; 0 failed; 0 filtered out
```

## Expected output

Source and standalone Wasm runs print exactly the following on stdout, with empty stderr (this is checked by `crates/memobits-cli/tests/examples_documented.rs`).

```text
LMT BID id=101 status=OPEN filled=0 rem=10 fills=0
LMT BID id=102 status=OPEN filled=0 rem=12 fills=0
LMT ASK id=201 status=OPEN filled=0 rem=8 fills=0
LMT ASK id=202 status=OPEN filled=0 rem=6 fills=0
LMT ASK id=203 status=OPEN filled=0 rem=10 fills=0
Book: bid=100.50 ask=101.00 spread=0.50 fills=0 vol=0
  Bids: 100.50x12(1) 100.00x10(1)
  Asks: 101.00x14(2) 102.00x10(1)
REDUCE  id=102 status=OPEN filled=0 rem=5 fills=0
CANCEL  id=101 removed=true
LMT BID id=103 status=FILLED filled=10 rem=0 fills=2
IOC BID id=104 status=PARTIAL filled=4 rem=0 fills=1
MKT BID id=105 status=FILLED filled=6 rem=0 fills=1
Book: bid=100.50 ask=102.00 spread=1.50 fills=4 vol=20
  Bids: 100.50x5(1)
  Asks: 102.00x4(1)
Trade tape:
  seq=7 buy=103 sell=201 px=101.00 qty=8
  seq=8 buy=103 sell=202 px=101.00 qty=2
  seq=10 buy=104 sell=202 px=101.00 qty=4
  seq=12 buy=105 sell=203 px=102.00 qty=6
Notional=202600 ticks, fills>=102.00=1, invariants=true
Result: Ok(i32(0))
```
