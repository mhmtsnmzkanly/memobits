# B+Tree index with rollback

An experimental transactional key-value index for the `[host.cli]`
host. It keeps a B+Tree in one flat arena of `u64` words, takes keys and values
from standard input, and supports `BEGIN`, `COMMIT`, and `ROLLBACK` through an
undo log. It is a stress test of the engine's ownership rules (`share`,
`borrow`, moves out of lists, and loop borrows), not a real database: nothing
is persisted between runs and there is no concurrency.

- [src/btree.mb](src/btree.mb): the arena layout, search, leaf and internal
  splits, insert with an upward split pass, lazy delete, and an arena capacity
  limit. Its `test fn` items cover splits, ascending inserts that grow the tree
  to depth 3, update and delete, and the capacity limit.
- [src/tx.mb](src/tx.mb): the transaction manager and undo log. `tx_put` and
  `tx_remove` log the previous state of a key inside a transaction, `tx_commit`
  clears the log, and `tx_rollback` replays it newest first. Its `test fn`
  items cover rollback of updates, inserts, and deletes, rollback after
  split-causing writes, and the undo-log checks.
- [src/main.mb](src/main.mb): the REPL. It prints the `db-tx> ` prompt, reads a
  line with `read_scalar`, and dispatches the command.

## Commands

Keywords are case-insensitive. Words split on spaces, tabs, carriage returns,
and commas. Keys and values are unsigned decimal numbers of at most 18 digits.

```text
BEGIN                 start a transaction (transactions do not nest)
INSERT <key> <value>  write a key (logged when a transaction is active)
SELECT <key>          print VALUE <v> or NOT FOUND
DELETE <key>          remove a key (logged when a transaction is active)
COMMIT                keep the transaction's writes and clear its log
ROLLBACK              undo the transaction's writes, newest first
```

Writes outside a transaction are applied immediately and are not logged.
Errors print `ERROR: ...` and the REPL continues. At end of input an open
transaction is rolled back, then the session ends with `End of input.`.

Run from the repository root and pipe commands through standard input:

```sh
printf 'INSERT 1 100\nBEGIN\nINSERT 1 111\nROLLBACK\nSELECT 1\n' | cargo run -p memobits-cli -- run --project examples/apps/btree-tx/project.toml --allow console
cargo run -p memobits-cli -- build --core --project examples/apps/btree-tx/project.toml
cargo run -p memobits-cli -- run examples/apps/btree-tx/target/cli/btree-tx.wasm --allow console < commands.txt
```

Run the standalone Wasm artifact with `--allow console` to grant console access.

## Design

- **Arena instead of pointers.** Node `n` occupies `NODE_WORDS` words of one
  `List<u64>`, starting at `1 + n * NODE_WORDS`. Each node stores its key count,
  a leaf flag, `SLOT` keys, and `SLOT` values or child ids. Word 0 holds the
  root id. Child links are plain indices, so no `Box` or reference is needed.
- **Methods on the owner.** `Tree { arena }` owns the list. Callers use
  `tree.insert(k, v)`, `tree.search(k)`, `tree.delete(k)` and friends, and the
  transaction functions take the whole tree by `share`; the private `*_in`
  helpers in `btree.mb` work on the arena list the methods lend them.
- **Iterative descent.** `record_path` stores the node ids and the child index
  taken at each level, so insert splits go upward without recursion.
- **Undo log.** Each record is `(key, old_value, existed)`. Rollback walks the
  log from the newest record, restoring `old_value` or deleting a key that did
  not exist before.

## Capacity and rollback

The arena has 1024 node slots. When fewer than 16 remain, `insert` refuses
an insertion that needs a split. Updates and writes to a vacant leaf slot
still work. Lazy deletion keeps each node and its separator bounds.
Rollback walks the log with `reversed` and restores removed values even
when the arena has reached its split limit. The tree never shrinks.

The program supports one active transaction. A second `BEGIN` leaves the
first transaction intact. `COMMIT` clears the log.

## Tests

`test fn` items live in `src/btree.mb` and `src/tx.mb`.

```sh
cargo run -p memobits-cli -- test --project examples/apps/btree-tx/project.toml --allow console
```

The report ends with:

```text
test result: ok. 8 passed; 0 failed; 0 filtered out
```

## Expected output

With no input (standard input at EOF), the REPL prints one prompt, reports the
end of input, and stops cleanly:

```text
db-tx> 
End of input.
Result: i32(0)
```
