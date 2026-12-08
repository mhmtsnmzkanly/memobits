# B+Tree index with rollback

An experimental transactional key-value index for the `[host] profile = "cli"`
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
printf 'INSERT 1 100\nBEGIN\nINSERT 1 111\nROLLBACK\nSELECT 1\n' | cargo run -p memobits-cli -- run --project examples/apps/btree-tx/project.toml
cargo run -p memobits-cli -- build --project examples/apps/btree-tx/project.toml
cargo run -p memobits-cli -- run examples/apps/btree-tx/target/memobits/app.wasm --project examples/apps/btree-tx/project.toml < commands.txt
```

The standalone Wasm artifact needs the project manifest for its CLI host
imports, as the other interactive projects do.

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

## Scope and deviations from the task specification

- Types are plain `u64` and `u32`, not the `Key`, `Value`, and `NodeId` aliases.
  The specified struct and signature forms are pseudo-syntax, so the real
  Memobits forms are used instead.
- The tree functions are named `insert`, `search`, and `delete`. `insert`
  returns `bool` (false when the arena is nearly full) instead of `try TreeFull`,
  and `search` returns `u64?` instead of `Value? try NotFound`.
- Deletion is lazy: entries leave their leaf, but nodes are never merged or
  rebalanced. Separators stay valid bounds, so searches remain correct, but the
  tree never shrinks.
- The arena holds at most `MAX_NODES` (1024) nodes. Inserts stop once fewer
  than `MARGIN` (16) free node slots remain.
- `test_concurrent_tx_isolation` was replaced by `test_undo_log_integrity`.
  Isolation between concurrent transactions cannot be exercised in a
  single-threaded program, so the test checks what can be checked instead:
  a nested `BEGIN` is rejected without disturbing the active transaction,
  every write adds one undo record, rollback of two writes to one key restores
  the state from before `BEGIN`, and `COMMIT` clears the log.

## Tests

`test fn` items live in `src/btree.mb` and `src/tx.mb`.

```sh
cargo run -p memobits-cli -- test --project examples/apps/btree-tx/project.toml
```

The report ends with:

```text
test result: ok. 7 passed; 0 failed; 0 filtered out
```

## Expected output

With no input (standard input at EOF), the REPL prints one prompt, reports the
end of input, and stops cleanly:

```text
db-tx> 
End of input.
Result: i32(0)
```
