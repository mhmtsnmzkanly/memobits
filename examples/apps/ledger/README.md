# ledger

Double-entry accounting ledger in Memobits with integer minor units (cents),
chart-of-accounts sorting, draft staging, journal posting, idempotent entry
voiding/reversals, period-end closing, and trial balance reporting.

Features exercised: `T ?! E` three-way outcomes (`Ok(Some(v))`, `Ok(None)`,
`Err(e)`), `try ... else`, `is_some`/`is_none`/`is_ok`/`is_err`, `List::insert`
and `List::remove`, `const` arrays (`KIND_DEBIT_NORMAL`, `DEFAULT_BASE_CODES`),
numeric suffixes (`0u32`, `100i64`), `char as u32`, `Box<TrialBalance>`,
closures (`borrow fn(...)`), `write_str`, and string interpolation.

Run from the repository root.

```sh
cargo run -p memobits-cli -- run --project examples/apps/ledger/project.toml --allow console
cargo run -p memobits-cli -- build --core --project examples/apps/ledger/project.toml
cargo run -p memobits-cli -- run examples/apps/ledger/target/cli/ledger.wasm --allow console
```

## Tests

`test fn` items check this project. `mb test` runs each one in a fresh instance; `mb build` and `mb run` leave them out of the artifact.

```sh
cargo run -p memobits-cli -- test --project examples/apps/ledger/project.toml --allow console
```

The report ends with this summary line (checked by `crates/memobits-cli/tests/examples_documented.rs`):

```text
test result: ok. 12 passed; 0 failed; 0 filtered out
```

## Expected output

Source and standalone Wasm runs print exactly the following on stdout, with empty stderr (this is checked by `crates/memobits-cli/tests/examples_documented.rs`).

```text
=== Pre-Close Trial Balance ===
  1000 Cash [Asset]: $5300.00
  1200 Accounts Receivable [Asset]: $1000.00
  2000 Accounts Payable [Liability]: $150.50
  3000 Owner Equity [Equity]: $5000.00
  4000 Consulting Revenue [Revenue]: $2500.00
  5000 Rent Expense [Expense]: $1200.00
  5100 Supplies Expense [Expense]: $150.50
  Totals: DR $9151.50 / CR $9151.50 (balanced=true)
Total Assets (closure query): $6300.00
=== Post-Close Trial Balance ===
  1000 Cash [Asset]: $5300.00
  1200 Accounts Receivable [Asset]: $1000.00
  2000 Accounts Payable [Liability]: $150.50
  3000 Owner Equity [Equity]: $6149.50
  4000 Consulting Revenue [Revenue]: $0.00
  5000 Rent Expense [Expense]: $0.00
  5100 Supplies Expense [Expense]: $0.00
  Totals: DR $13002.00 / CR $13002.00 (balanced=true)
Ending Equity: $6149.50
Result: Ok(i32(0))
```
