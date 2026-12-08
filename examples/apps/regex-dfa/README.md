# Regex to DFA compiler with Hopcroft minimization

An interactive compiler for a small regular-expression language. It parses a
pattern into a syntax tree, builds a Thompson NFA, runs subset construction to
get a DFA, minimizes the DFA with Hopcroft's partition refinement, and matches
text against the minimized automaton. The program reads standard input and
writes standard output through the `memobits:console` CLI host imports.

Source layout:

- [`src/regex.mb`](src/regex.mb): recursive-descent parser and the syntax tree arena.
- [`src/nfa.mb`](src/nfa.mb): Thompson construction and epsilon closure.
- [`src/dfa.mb`](src/dfa.mb): subset construction, Hopcroft minimization, matching, and the `compile` pipeline.
- [`src/main.mb`](src/main.mb): the `pattern:` / `text:` REPL loop.

## Language

- Alphabet: the letters `a` to `z` only.
- Operators: `|` (alternation), `*` (Kleene star, repeatable as `a**`), `()`
  grouping, and implicit concatenation.
- The empty pattern matches only the empty text. An empty group or alternative
  (`()`, `a|`, `|a`) is a syntax error. Other characters (`+`, `?`, `.`, digits,
  capitals) are syntax errors reported with their zero-based offset.

Not supported: `+`, `?`, character classes, `.`, anchors, counted repetition,
and escapes. Text must consist of `a` to `z`.

## Design

- **Syntax tree as an arena, not a `Box` tree.** The spec sketched
  `AstNode = enum { Literal, Concat(Box, Box), ... }`. The tree is instead a
  flat `List<u32>` where node `i` owns four slots: kind, left child, right
  child, and value. Index arithmetic keeps the parser, the NFA builder, and
  the tests on the same plain representation. The recursive-descent parser
  returns `u32 ! RegexError` and passes failures up with postfix `?`.
- **NFA as flat triples.** Each edge is `(from, symbol, to)` in one `List<u32>`.
  Symbol 26 is the epsilon marker. The spec's `List<NfaState>` with nested
  transition lists was replaced to keep one flat representation.
- **DFA as a total transition table.** `trans[state * 26 + symbol]` is a
  `List<u32>`, and accepting flags are a `List<u32>` of 0/1 values. The empty NFA
  set is an ordinary state, so every symbol has a target and no sentinel is
  needed. Subset construction keeps each DFA set as a sorted slice of one flat
  list, which avoids nested lists.
- **Hopcroft minimization over that table.** Blocks are relabeled in place. Each
  splitter block refines every block by its predecessor set, and a split block
  contributes its smaller half to the worklist when it is not already waiting.
  The minimized DFA is renumbered so that its start state is 0.
- **Limits.** Patterns are capped at 256 scalars per input line. The subset
  construction stops with an error when it would exceed 512 DFA states.

## Interactive use

Each line is either `pattern: <regex>`, which compiles the pattern and reports
the sizes, or `text: <word>`, which prints `MATCH` or `NO MATCH` against the
last compiled pattern. Blank lines are ignored. End of input ends the session.

```text
regex> pattern: (a|b)*c
ast nodes: 6
nfa states: 10
dfa states: 5
minimized dfa states: 3
regex> text: aababc
MATCH
regex> text: aababcx
NO MATCH
```

Run it from the repository root with input piped or redirected:

```sh
printf 'pattern: (a|b)*c\ntext: aababc\n' | cargo run -p memobits-cli -- run --project examples/apps/regex-dfa/project.toml
cargo run -p memobits-cli -- build --project examples/apps/regex-dfa/project.toml
cargo run -p memobits-cli -- run examples/apps/regex-dfa/target/memobits/app.wasm --project examples/apps/regex-dfa/project.toml < input.txt
cargo run -p memobits-cli -- exec examples/apps/regex-dfa/target/memobits/app.wasm --project examples/apps/regex-dfa/project.toml < input.txt
```

The standalone Wasm artifact needs the project manifest for its CLI host
imports, as the other interactive examples do.

## Tests

`test fn` items in each module check the parser's tree shape and syntax
errors, Thompson epsilon edges and closure, subset construction determinism,
Hopcroft minimization sizes, and minimized-DFA matching.

```sh
cargo run -p memobits-cli -- test --project examples/apps/regex-dfa/project.toml
```

The report ends with:

```text
test result: ok. 8 passed; 0 failed; 0 filtered out
```

## Expected output

With no input (standard input at EOF), the prompt is printed once, the line is
ended, and the program returns `0`:

```text
regex> 
Result: i32(0)
```
