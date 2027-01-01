# Mini VM

Run a small integer program from standard input. The Memobits frontend
scans ASCII tokens and UTF-8 literals, compiles expressions with an operator stack and patches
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

For a REPL, the standalone Wasm target and a browser demo, see the
[playground and emitter](web/README.md).

## Language

```text
program   = (statement | declaration)* "R" expression ";"
declaration = function | "M" variable "{" function* "}"
            | "L" variable "[" decimal "]" ";"
            | "S" variable "{" variable ("," variable)* "}" ";"
            | "T" variable "=" quotedUTF8 ";"
function = "F" variable "(" variable ")" "{" "R" expression ";" "}"
place     = variable | variable "[" expression "]" | variable "." variable
statement = place "=" expression ";"
          | ("I" | "W") expression "{" statement* "}"
expression = atom (operator atom)*
atom      = decimal | place | "(" expression ")"
          | (variable ".")? variable "(" expression ")"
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

## Calls, data and namespaces

```text
M m { F f(x){ R x*x; } }
S p{x,y};
T s="abc";
L a[4];
a[1]=m.f(6);
p.x=a[1]+s[2]-s[0];
R p.x+4;
```

This returns 42. Functions take one integer. A parameter shadows the
corresponding scalar global for that call. Every other scalar read sees the
current globals. Function names resolve in source order including the
current declaration. Use the qualified name for functions in a namespace,
even within that namespace. A cycle ends at the call-depth or fuel limit.
Declarations are top-level only. Namespaces group functions within the
same input. No filesystem imports occur.

Scalars, aggregates and functions have separate name tables. Lists have
a positive fixed length. Record fields are distinct single-letter names.
Both use zero-initialized integer slots. Text is a nonempty immutable
sequence of validated UTF-8 bytes between double quotes, without escapes.
Indexing text returns a byte, not a Unicode scalar. Invalid UTF-8 reports
the start of the literal contents. Each execution owns one zeroed arena
of 1024 cells shared by lists, fields and text bytes. The entire arena
expires on return or error. There is no guest-visible heap or GC.

## Programs and compiler experiment

```sh
mb run --allow console --exit-code < programs/map.mini
mb run --allow console --exit-code < programs/bootstrap.mini
```

Both print 42. The [map exercise](programs/map.mini) uses linear probing
over eight slots with three colliding keys and one update. The input is
fixed and known to fit. This is an application of lists, not a built-in
map. The [bootstrap experiment](programs/bootstrap.mini) compiles the
embedded Mini expression program into opcode, argument and offset triples
and evaluates them with a second stack machine written in Mini. It accepts
a trusted subset of the form `R 3+4*9+3;` with up to ten single digits and
addition and multiplication. It assumes valid input. It cannot compile
its own source or the full language.

The regular CLI runs the original bytecode, preserving diagnostics and
fuel accounting. The library's compile path first runs that same bounded
VM. Only successful closed programs proceed to the [expression forest](src/fold.mb)
and Wasm backend. The forest indexes literal arithmetic subtrees, folds
checked operations in postorder and keeps instruction addresses stable
with no-ops. Calls, variable reads and control flow break the fold region.
This is a partial expression AST. Statements use patched bytecode directly.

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
| 4 | Over 4096 input bytes, 64 blocks, 128 pending operators including parentheses, 128 stack values, 64 call frames, 1024 arena cells, 4096 bytecode instructions or refused bytecode reservation |
| 5 | Variable read before initialization |
| 6 | Division or remainder by zero |
| 7 | Instruction budget exhausted |
| 8 | Missing or duplicate declaration, invalid field or immutable byte write |
| 9 | Negative or out-of-bounds index |

Bytecode is private to this compilation. The executor trusts compiler
invariants for stack balance, variable indices and jump addresses.
There is no external bytecode loader or debugger.

## Tests

```sh
mb test --allow console
python3 verify.py
python3 verify.py --wasm
```

```text
test result: ok. 9 passed; 0 failed; 0 filtered out
```

The Python driver builds one temporary Core artifact, prints its SHA-256
and checks 74 programs per engine on Wasmi and Wasmtime. It computes
integer reference results directly and checks exact output, error offsets
and exit status, including malformed bytes and resource boundaries.
With Bash and Node, --wasm also tests the shared compiler session over
the same cases, substituting the CLI demo for empty input. It checks the
54 successful cases for deterministic Wasm and repeats execution. These
include four small bootstrap expressions.

## Expected output

```sh
mb run --allow console </dev/null
```

```text
42
Result: Ok(i32(0))
```
