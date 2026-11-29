# Bounded ASCII regex fixture

The [implementation](src/main.mb) parses a small regular expression into
postfix tokens, compiles them into a Thompson NFA, then matches with deduplicated
active-state sets. The compiler and matcher use fixed-capacity arrays. The input
limit is 128 ASCII bytes. The NFA has at most 128 states and the compiled
character classes have at most 128 ranges total. Epsilon closure marks states
when enqueued, so nullable loops cannot add duplicate work. Search tries each
possible start offset and advances at most 128 bytes per start.

Supported syntax consists of ASCII literals, `.`, character classes with one or
more literals or ascending ranges (for example `[a-cx-z]`), grouping with
`(...)`, alternation with `|`, and `*`, `+`, and `?`. Concatenation is implicit.
Dot matches any ASCII byte, including newline. A backslash escapes the next
ASCII byte; `\n`, `\r`, and `\t` denote newline, carriage return, and tab.
Escapes work inside and outside classes. Empty patterns match the empty input.
Empty classes, groups, and alternatives are syntax errors. Negated classes,
`^`, `$`, and braces are unsupported. Non-ASCII patterns and inputs are
rejected.

`search(pattern, input)` returns `(found, start, end)`, with a half-open byte
range. It chooses the leftmost match, then the longest match at that start.
Alternation order does not affect this rule. A nullable pattern can return
an empty range. A miss returns `(false, -1, -1)`. Search reports offsets
in bytes and validates the complete input as ASCII before searching.

`main` checks the full-match and substring-search APIs, then returns `Ok(0)`.

`RegexError` code 1 reports invalid syntax with a zero-based pattern byte
offset, or an input byte offset for non-ASCII input. Code 2 reports exhausted
pattern, range table, NFA, or input capacity and has no offset.

From the repository root, run the source and build the standalone artifact in
a temporary directory:

```sh
cargo run -p memobits-cli -- run --project examples/apps/regex/project.toml
artifact_dir=$(mktemp -d)
cargo run -p memobits-cli -- build --project examples/apps/regex/project.toml --output "$artifact_dir/regex.wasm"
cargo run -p memobits-cli -- run "$artifact_dir/regex.wasm"
```

## Tests

`test fn` items check literals, dot, classes and escapes, grouping, precedence,
all three quantifiers, nullable loops, leftmost-longest search and its offsets,
syntax failures, and input, class-range, and NFA capacity boundaries.

```sh
cargo run -p memobits-cli -- test --project examples/apps/regex/project.toml
```

The test report ends with:

```text
test result: ok. 9 passed; 0 failed; 0 filtered out
```

## Expected output

Source and standalone Wasm runs print exactly this on stdout, with empty stderr:

```text
Result: Ok(i32(0))
```
