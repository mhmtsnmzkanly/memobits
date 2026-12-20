# log-analyzer

Structured log parser and UNIX-style `grep | sort | uniq -c` pipeline over `List<string>`.

In [log.mb](src/log.mb), the first `?` in `extract_status` exits when
the key is missing. A `loop let Some(b)` reads the numeric suffix until
the first non-digit or the end of the message. [pipeline.mb](src/pipeline.mb)
uses `let Some(...) := ... else` to reject missing log delimiters.

Features exercised: `List<string>` and `List<UniqCount>` (`insert`/`remove` insertion sort, `push`), recursive `Box<FilterExpr>` AST, `LogLevel` / `FilterExpr` / `SortOrder` enums, `LogEntry ?! ParseError` (`T ?! E`) with derived `Error`, `is_some`/`is_none`/`is_ok`/`is_err`, `const` severity weight array, `char as u32` smart-case check, closures (`borrow fn(...)`), numeric suffixes (`0u32`, `48u8`), and `write_str` CLI output with string interpolation.

The response histogram uses Core `IntMap<i32>` for the five possible
HTTP status families. Missing and invalid codes are skipped. Ordered
visits print families in first-seen order, independently of the sorted
signature report.

Modules:
- `src/text_ops.mb`: UTF-8 lexicographic comparison, ASCII case-insensitive substring search, `char as u32` uppercase detection, line splitting (`\n` / `\r\n`), checked `u32` parsing.
- `src/log.mb`: `LogLevel` severity table, `ParseError`, `LogEntry ?! ParseError` parser (`status=` extraction, comment/blank skip), signature formatter.
- `src/pipeline.mb`: `FilterExpr` evaluator (`Box`), closure-based `grep_with`/`grep_pattern`/`grep_smart_case`, in-place `List::remove`/`insert` sorting, `uniq_count`, and frequency-sorted pipeline.
- `src/main.mb`: deterministic sample gateway log corpus driver emitting CLI output via `write_str`.

Run from the repository root.

```sh
cargo run -p memobits-cli -- run --project examples/apps/log-analyzer/project.toml --allow console
cargo run -p memobits-cli -- build --core --project examples/apps/log-analyzer/project.toml
cargo run -p memobits-cli -- run examples/apps/log-analyzer/target/cli/log-analyzer.wasm --allow console
```

## Tests

`test fn` items check this project. `mb test` runs each one in a fresh instance; `mb build` and `mb run` leave them out of the artifact.

```sh
cargo run -p memobits-cli -- test --project examples/apps/log-analyzer/project.toml --allow console
```

The report ends with this summary line (checked by `crates/memobits-cli/tests/examples_documented.rs`):

```text
test result: ok. 16 passed; 0 failed; 0 filtered out
```

## Expected output

Source and standalone Wasm runs print exactly the following on stdout, with empty stderr (this is checked by `crates/memobits-cli/tests/examples_documented.rs`).

```text
parse error line=12 code=2
parsed=9 skipped=2 errors=1 max_weight=60
2xx=3
4xx=3
5xx=3
grep -S timeout (2):
  [ERROR] db: connection Timeout status=504
  [ERROR] db: connection timeout status=504
pipeline | sort | uniq -c:
  3 [ERROR] auth: token expired status=401
  1 [ERROR] db: connection Timeout status=504
  1 [ERROR] db: connection timeout status=504
  1 [FATAL] db: pool exhausted status=503
  1 [WARN] db: slow query status=200
Result: Ok(i32(0))
```
