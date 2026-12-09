# Interactive mini SQL REPL

An interactive, in-memory table REPL for the `[host] profile = "cli"` host. It
reads one statement per line from standard input, keeps rows of
`(id, age, score)` in a `List<Row>`, and prints query results as a plain text
table. This is an experiment in the engine's limits (structs in lists, enum
payloads, text parsing over scalars), not a real database.

- [src/table.mb](src/table.mb): the `Row`, `Table`, and `Filter` types, row
  insertion, and `select_all` / `select_where` copies in insertion order, with
  the `test fn` checks for filtering and insertion.
- [src/parser.mb](src/parser.mb): a tokenizer that splits lines into words at
  spaces, tabs, carriage returns, and commas, and a parser that turns words into
  a `Statement` enum. Its `test fn` checks cover tokenizing, an `INSERT`
  statement, and an unknown command.
- [src/main.mb](src/main.mb): the REPL loop. It prints the `sql> ` prompt, reads
  a line with `read_line`, runs the statement, and prints results with
  `write_scalar`.

Supported statements (keywords and column names are case-insensitive):

```text
INSERT <id>, <age>, <score>
SELECT *
SELECT * WHERE <id|age|score> <=|<|>  <number>
EXIT
```

Numbers are unsigned decimal integers of at most nine digits. Invalid input
prints `Error <code>: invalid statement` and the REPL continues. Error codes are
stored in the built-in `Error { code }` type: 1 syntax, 2 unknown column, 3 bad
number, 4 unknown operator, 5 unknown command. End of input (EOF) ends the
session cleanly with `Result: i32(0)`.

Run from the repository root. Input is read from standard input, so pipe a
file of statements, one per line:

```sh
printf 'INSERT 1, 30, 95\nINSERT 2, 18, 70\nSELECT * WHERE age > 20\nEXIT\n' | cargo run -p memobits-cli -- run --project examples/apps/minisql/project.toml
cargo run -p memobits-cli -- build --project examples/apps/minisql/project.toml
cargo run -p memobits-cli -- run examples/apps/minisql/target/memobits/app.wasm --project examples/apps/minisql/project.toml < statements.sql
```

Because the program is interactive, the standalone Wasm artifact also needs the
project manifest for its CLI host imports (as `text-io` and `hangman` do).

Current limits: rows are not persisted between runs, there is no primary key
(duplicate ids are accepted), and `SELECT` supports only `*` with at most one
`WHERE` condition. Column values are `u32`, so there are no negative numbers.

## Tests

`test fn` items in `src/table.mb` and `src/parser.mb` cover the age filter
(`WHERE age > 20`), row insertion, tokenizing, parsing an `INSERT` statement,
and rejecting an unknown command.

```sh
cargo run -p memobits-cli -- test --project examples/apps/minisql/project.toml
```

The report ends with:

```text
test result: ok. 5 passed; 0 failed; 0 filtered out
```

## Expected output

With no input (standard input at EOF), the REPL prints one prompt, reports the
end of input, and stops cleanly:

```text
sql> 
End of input.
Result: i32(0)
```

## Sample session

```stdin
INSERT 1, 30, 95
INSERT 2, 18, 70
SELECT * WHERE age > 20
EXIT
```

```text
sql> OK
sql> OK
sql> id | age | score
1 | 30 | 95
1 row(s)
sql> Bye
Result: i32(0)
```
