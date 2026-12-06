# Interactive ASCII flowchart renderer

An experimental terminal tool for the `[host] profile = "cli"` host. Each line
you type is a small Mermaid-like statement. The program keeps every node and
edge it has seen and redraws the whole diagram as ASCII boxes and arrows.

Accepted lines (ids are ASCII without spaces):

- `A[Start]` defines a node with id `A` and label `Start`.
- `A[Start] --> B[Process]` defines both nodes and an edge from `A` to `B`.
- `exit` ends the session. End of input (EOF) also ends it.

Anything else prints a short parse error and the diagram is left unchanged.

- [src/flow.mb](src/flow.mb): the `FlowGraph` state (`List<Node>` and
  `List<Edge>`, all text stored as `List<u32>` Unicode scalars), the line
  parser `parse_mermaid_line`, the renderer `render_ascii_box`, and the
  `test fn` checks.
- [src/main.mb](src/main.mb): the terminal loop. It reads scalars with
  `read_scalar`, writes them with `write_scalar`, and returns `0` on `exit` or
  EOF.

Behavior notes:

- Every edge draws its source box, a downward arrow centred under that box,
  and its target box, followed by a blank line. A node that takes part in
  several edges is drawn once per edge. This keeps the renderer a simple
  per-edge layout rather than a graph layout.
- Node ids are compared exactly. Repeated definitions of a node keep the first
  label.
- The parser reads one line at a time and does not validate trailing text after
  the target node.

Run from the repository root. Input comes from standard input, so pipe a file
of statements, one per line:

```sh
printf 'A[Start] --> B[Process]\nB[Process] --> C[Done]\nexit\n' | cargo run -p memobits-cli -- run --project examples/apps/ascii-flow/project.toml
cargo run -p memobits-cli -- build --project examples/apps/ascii-flow/project.toml
cargo run -p memobits-cli -- run examples/apps/ascii-flow/target/memobits/app.wasm --project examples/apps/ascii-flow/project.toml < statements.txt
```

Because the program is interactive, the standalone Wasm artifact also needs the
project manifest for its CLI host imports (as `text-io` does).

## Tests

`test fn` items in `src/flow.mb` cover parsing a standalone node (id and label)
and rendering one edge between two nodes, checking the exact ASCII layout.

```sh
cargo run -p memobits-cli -- test --project examples/apps/ascii-flow/project.toml
```

The report ends with:

```text
test result: ok. 2 passed; 0 failed; 0 filtered out
```

## Expected output

With no input (standard input at EOF), the session shows the prompt once and
stops cleanly:

```text
flow> 
Input ended.
Result: i32(0)
```
