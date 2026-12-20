# Interactive Mini LISP REPL

An interactive read-eval-print loop for a small prefix-notation (LISP-style)
language, for the `[host.cli]` host. Each line of standard input is
one expression. The REPL prints `mlisp> ` as a prompt, then the result as
`=> N`. The session ends at `exit` or at end of input (EOF).

The language has 32-bit signed integer atoms and parenthesized calls. A call
`(op arg ...)` applies a single-character operator to its operands:

- `+` sums its operands (no operands gives `0`).
- `*` multiplies its operands (no operands gives `1`).
- `-` negates a single operand, or subtracts every following operand from the
  first one.
- `/` divides the first operand by each following operand, truncating toward
  zero.

Calls nest, so `(* (+ 2 3) 4)` evaluates to `20`.

Errors are reported on the same line and the REPL keeps going:

- `error: syntax` for malformed input, such as an unclosed `(`, a stray `)`, or
  an atom followed directly by letters.
- `error: evaluation failed` for an unknown operator, division by zero, or an
  intermediate result outside the `i32` range.

Blank lines are ignored. Integer literals are limited to magnitudes of at most
`200000000` so that the parser cannot overflow.

- [src/parser.mb](src/parser.mb): the `Expr` tree type (`Int` and `Call`) and the
  recursive-descent parser over a `List<u32>` of Unicode scalars, with a `Cursor`
  position.
- [src/eval.mb](src/eval.mb): the evaluator, the `Error` codes, and the
  `test fn` checks, including a helper that parses and evaluates a string.
- [src/main.mb](src/main.mb): the terminal loop. It reads a line with
  `read_line`, iterates Unicode scalars and uses `write_str` with interpolation, and
  returns `0` at `exit` or EOF.

Run from the repository root. The REPL reads standard input, so pipe or redirect
expressions, one per line:

```sh
printf '(+ 10 20)\n42\nexit\n' | cargo run -p memobits-cli -- run --project examples/apps/repl/project.toml --allow console
cargo run -p memobits-cli -- build --core --project examples/apps/repl/project.toml
cargo run -p memobits-cli -- run examples/apps/repl/target/cli/repl.wasm --allow console < expressions.txt
cargo run -p memobits-cli -- run --engine wasmtime examples/apps/repl/target/cli/repl.wasm --allow console < expressions.txt
```

Run the standalone Wasm artifact with `--allow console` to grant console access.

## Tests

`test fn` items in `src/eval.mb` cover addition, a nested expression, bare and
negative integers, subtraction and division, empty `+` and `*`, division by
zero, overflow, an unknown operator, and several syntax errors.

```sh
cargo run -p memobits-cli -- test --project examples/apps/repl/project.toml --allow console
```

The report ends with:

```text
test result: ok. 11 passed; 0 failed; 0 filtered out
```

## Expected output

With no input (standard input at EOF), the REPL prints one prompt, ends the line
and returns `0`:

```text
mlisp> 
Result: i32(0)
```

## Sample session

```stdin
(+ 10 20)
42
(* -32768 65536)
(- (* -32768 65536))
exit
```

```text
mlisp> => 30
mlisp> => 42
mlisp> => -2147483648
mlisp> error: evaluation failed
mlisp> Result: i32(0)
```
