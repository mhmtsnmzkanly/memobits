# Mini compiler and playground

From `examples/apps/mini-vm` run the following with Bash, the default
`mb` on PATH, Node 20+ and Python 3. The test driver also requires
Playwright and Chromium.

```sh
bash build.sh
node tools/mini.mjs programs/bootstrap.mini sample.wasm
node tools/verify.cjs
python3 verify.py --wasm
python3 -m http.server 8091 --directory target/site --bind 127.0.0.1
```

Open http://127.0.0.1:8091/ in Chromium. Edit an example and press
Ctrl+Enter or Run. Save the verified module before changing the input.
The dedicated Worker compiles and runs each submission. The page
discards the Worker on cancellation, edits or a five-second deadline.
The deadline covers loading and compilation as well as execution.
The compiler enforces a 4096-byte UTF-8 input limit.

## Terminal

`node tools/mini.mjs` reads one complete statement or return query
per line. It retains successful statements as source and reruns them
with each query. Use `:show`, `:reset` or `:quit`. The source and step
limits apply to the replay as a whole. Failure leaves the previous
prefix intact. A failed statement can report an offset after the prefix.
The CLI assumes trusted local files and uses no Worker.

```sh
printf 'a=7;\nR a*6;\n:quit\n' | node tools/mini.mjs
node -e 'WebAssembly.instantiate(require("fs").readFileSync("sample.wasm")).then(({instance}) => console.log(instance.exports.main()))'
```

Both examples print 42. The file command refuses to overwrite an existing
path. The emitted file is standalone Core WebAssembly. It exports
`main() -> i32` and requires no imports, Memobits locator or browser SDK.

## Pipeline and scope

[Mini](../src/main.mb) parses a closed program, resolves declarations
and runs the checked bytecode before code generation. It can only export
programs that succeed within the interpreter's bounds. The compiler has
no external inputs during guest execution. Source input goes through the
trusted SDK list adapter. The JS host interprets the result's u32 bits
as a signed i32 and does not compile expressions or generate instructions.

[The expression pass](../src/fold.mb) replaces proven literal subtrees.
[The emitter](../src/wasm.mb) skips folded false conditions and their
bodies, maps loops to structured branches, and lowers calls to native
Wasm functions. It writes signed and unsigned LEB128 and separate
type, function, memory, global, export and code sections. One private
64 KiB page backs the aggregate arena. Each entry resets all 26 globals
and the 4096-byte arena. The preflight is essential because the generated
module relies on the same deterministic path instead of duplicating the
VM's errors and step counter. Adding external inputs or mutable imports
would require a new safety analysis and runtime checks.

[The adapter](runtime.mjs) checks the result twice on the same instance
against the VM before offering a download. Run the standalone artifact
in a host with execution limits when handling untrusted files. No external
bytecode or user-supplied Wasm is accepted by the playground.
