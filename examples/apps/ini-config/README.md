# ini-config

INI configuration reader, layered resolver, editor, and schema validator (error tour).

In [set_entry](src/validator.mb), the indexed loop finds the section
without copying its entries. The `let Some(target_sec) := sec_idx else`
branch creates a missing section and returns. An existing section keeps
its position while the keys inside it stay sorted.

Modules:
- `src/types.mb`: `IniEntry`, `IniSection`, `IniDoc`, `ConfigLayer` (`Box<ConfigLayer>?` parent chain), `FieldRule`/`FieldKind`, and `IniError: Error` with 15 `IniErrorKind` variants.
- `src/parser.mb`: `parse_ini_into` with LF/CRLF handling, `#`/`;` comments, quoted values with `const` escape tables, `char as u32` scalar checks, and syntax error positions.
- `src/validator.mb`: `T ?! IniError` typed getters (`get_int`, `get_bool`, `get_port`), `List::insert`/`remove` editing (`set_entry`, `remove_entry`, `remove_section`), recursive `Box<ConfigLayer>` lookups, closure visitors (`visit_entries`, `count_entries_where`), and `validate_schema`.
- `src/main.mb`: parses a valid service config, exercises typed lookups, closures, edits, layered overrides, and runs a syntax + schema validation error tour via `write_str`.

Features exercised: `List::insert`/`remove`, `is_some`/`is_none`/`is_ok`/`is_err`, `T ?! E`, `Box`, closures (`borrow fn(...)`), `const` arrays, `char as u32`, numeric suffixes (`0u32`, `1i64`), `write_str`.

Run from the repository root.

```sh
cargo run -p memobits-cli -- run --project examples/apps/ini-config/project.toml --allow console
cargo run -p memobits-cli -- build --core --project examples/apps/ini-config/project.toml
cargo run -p memobits-cli -- run examples/apps/ini-config/target/cli/ini-config.wasm --allow console
```

## Tests

`test fn` items check this project. `mb test` runs each one in a fresh instance; `mb build` and `mb run` leave them out of the artifact.

```sh
cargo run -p memobits-cli -- test --project examples/apps/ini-config/project.toml --allow console
```

The report ends with this summary line (checked by `crates/memobits-cli/tests/examples_documented.rs`):

```text
test result: ok. 14 passed; 0 failed; 0 filtered out
```

## Expected output

Source and standalone Wasm runs print exactly the following on stdout, with empty stderr (this is checked by `crates/memobits-cli/tests/examples_documented.rs`).

```text
Parsed 6 entries, schema errors: 0
Resolved server: port=8080, tls=false, has_timeout=false
Entries in 6-char sections: 4
Entries dump:
  [server] host = 127.0.0.1 (line 3)
  [server] port = 8080 (line 4)
  [server] workers = 4 (line 5)
  [server] tls = off (line 6)
  [database] pool_size = 16 (line 9)
  [database] read_only = no (line 10)
After insert/remove (removed tls=true), server entries=4
Layered lookup: host=prod.internal (from prod), port=443, workers=4
Syntax error tour:
  unterminated_section: line 1:1 [UnterminatedSection] missing closing ']'
  empty_section: line 1:1 [EmptySectionName] section name cannot be empty
  trailing_section: line 1:10 [UnexpectedTrailing] unexpected trailing text after ']'
  missing_equals: line 2:1 [MissingEquals] expected '=' in key-value entry
  empty_key: line 2:1 [EmptyKey] key name cannot be empty
  duplicate_section: line 3:1 [DuplicateSection] duplicate section header
  duplicate_key: line 3:1 [DuplicateKey] duplicate key in section
  unterminated_quote: line 2:8 [UnterminatedQuote] unterminated quoted string
  invalid_escape: line 2:12 [InvalidEscape] unsupported escape sequence
Validation error tour:
  bad_types: 4 validation error(s)
    line 3:1 [OutOfRange] numeric value out of allowed range
    line 4:1 [InvalidInteger] expected signed integer value
    line 5:1 [InvalidBoolean] expected boolean (true/false/yes/no/on/off/1/0)
    line 7:1 [OutOfRange] numeric value out of allowed range
  missing_required: 3 validation error(s)
    line 1:1 [MissingRequiredKey] missing required key
    line 1:1 [MissingRequiredKey] missing required key
    line 1:1 [MissingRequiredKey] missing required key
  strict_unknowns: 2 validation error(s)
    line 5:1 [UnknownKey] unknown key in strict mode
    line 8:1 [UnknownSection] unknown section in strict mode
Result: Ok(i32(0))
```
