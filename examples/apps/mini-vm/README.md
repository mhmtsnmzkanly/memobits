# Mini VM

Run a small integer program from standard input. The Memobits frontend
scans ASCII bytes, compiles expressions with an operator stack and patches
forward branch destinations when it encounters closing braces. A separate
stack machine executes the resulting bytecode. No system calls or external
code are available to programs inside the VM.

Run from this directory with a default build of `mb` on PATH. The CLI
waits for end of input. Use `--exit-code` in pipelines for plain output.

```sh
printf 'a=1; b=1; W a<6 { b=b*a; a=a+1; } I b>100 { b=b-2; } R b;\n' | mb run --allow console --exit-code
```

The loop computes 5 factorial. The conditional subtracts two, giving 118.
A zero-byte input runs a built-in counting example. Whitespace alone is
a syntax error.

## Language

```text
program   = statement* "R" expression ";"
statement = variable "=" expression ";"
          | ("I" | "W") expression "{" statement* "}"
expression = atom (operator atom)*
atom      = decimal | variable | "(" expression ")"
variable  = a single lowercase ASCII letter
decimal   = one or more ASCII digits from 0 to 9
```

- Spaces, tabs, CR and LF separate tokens. Uppercase I tests once, W
  repeats while the condition is nonzero, R returns the final value.
- All variables have program scope. Reading a variable before its first
  executed assignment fails. A skipped branch can leave a variable unset.
- Operators from strongest to weakest are `* / %`, `+ -`, then `< >`.
  Equal precedence associates to the left. Comparisons return 1 or 0.
  For negative values use subtraction, for example `0-7`.
- Literals range from 0 through 2147483647. All calculations use checked
  signed 32-bit integers. Division truncates toward zero. The remainder
  has the sign of the dividend when nonzero.

## Limits and errors

The compiler checks the complete input before execution. Every bytecode
instruction contains an opcode, an operand and a zero-based source byte
offset. Numbers, loads, stores, binary operations, branch tests, loop
back edges and return each cost one instruction. The VM stops before
instruction 10001. Compilation and host execution have separate costs.
Outer host fuel, heap or output limits may interrupt the example first.

The CLI writes one decimal result to stdout on success. On failure it
prints `error CODE at OFFSET` to stderr and returns CODE when launched
with `--exit-code`. An offset equal to input length means end of input.

| Code | Meaning |
| --- | --- |
| 2 | Invalid syntax or unsupported byte |
| 3 | Literal or arithmetic overflow |
| 4 | Over 4096 input bytes, 64 blocks, 128 pending operators including parentheses, 128 stack values or refused bytecode reservation |
| 5 | Variable read before initialization |
| 6 | Division or remainder by zero |
| 7 | Instruction budget exhausted |

Bytecode is private to this compilation. The executor trusts compiler
invariants for stack balance, variable indices and jump addresses.
There is no external bytecode loader, debugger, function call or string
type in this example language.

## Tests

```sh
mb test --allow console
python3 verify.py
```

```text
test result: ok. 5 passed; 0 failed; 0 filtered out
```

The Python driver builds one temporary Core artifact, prints its SHA-256
and checks 53 programs per engine on Wasmi and Wasmtime. It computes
integer reference results directly and checks exact output, error offsets
and exit status, including malformed bytes and resource boundaries.

## Expected output

```sh
mb run --allow console </dev/null
```

```text
42
Result: Ok(i32(0))
```
