# Bounded ASCII regex fixture

The [implementation](src/main.mb) parses a small regular expression into
postfix tokens, compiles them into a Thompson NFA, then matches the whole input
with deduplicated active-state sets. The compiler and matcher use fixed-capacity
arrays. The input limit is 128 ASCII
bytes, and the NFA can have up to 128 states. Epsilon closure uses a queue that
marks states when enqueued, so nullable loops cannot add duplicate work.

Supported syntax consists of ASCII literals, `.`, one ascending range such as
`[a-z]`, grouping with `(...)`, alternation with `|`, and `*`, `+`, and `?`.
Concatenation is implicit. Dot matches any ASCII byte, including newline. Empty
patterns match the empty input. Empty groups and empty alternatives are syntax
errors. A class contains exactly one ascending ASCII range; negated classes,
multiple ranges, and escapes are not supported. Backslash is an ordinary
literal. `^`, `$`, and braces are unsupported; other ASCII bytes are literals
outside classes. Non-ASCII patterns and inputs are rejected.

`RegexError` code 1 reports invalid syntax with a zero-based pattern byte
offset, or an input byte offset for non-ASCII input. Code 2 reports exhausted
pattern/NFA/input capacity and has no offset. `main` matches `(ab|c)+d?` against
`abcabd` and `abcabx`, then returns `Ok(0)` if only the first input matches.

From the repository root, run the source and build the standalone artifact in
a temporary directory:

```sh
cargo run -p memobits-cli -- run --project examples/apps/regex/project.toml
artifact_dir=$(mktemp -d)
cargo run -p memobits-cli -- build --project examples/apps/regex/project.toml --output "$artifact_dir/regex.wasm"
cargo run -p memobits-cli -- run "$artifact_dir/regex.wasm"
```

## Tests

`test fn` items check literals, dot, classes, grouping, precedence, all three
quantifiers, nullable loops, syntax failures, and the input and NFA capacity
boundaries.

```sh
cargo run -p memobits-cli -- test --project examples/apps/regex/project.toml
```

The test report ends with:

```text
test result: ok. 7 passed; 0 failed; 0 filtered out
```

## Expected output

Source and standalone Wasm runs print exactly this on stdout, with empty stderr:

```text
Result: Ok(i32(0))
```
