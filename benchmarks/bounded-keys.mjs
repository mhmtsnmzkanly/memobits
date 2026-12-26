// Usage: node benchmarks/bounded-keys.mjs /path/to/mb
// Builds Core modules and compares bounded slots with Core integer collections.
import { mkdtempSync, mkdirSync, writeFileSync, readFileSync, rmSync } from 'node:fs';
import { tmpdir, cpus } from 'node:os';
import { join, resolve } from 'node:path';
import { spawnSync } from 'node:child_process';
import { performance } from 'node:perf_hooks';
import { instrument } from './wasm-reservations.mjs';

const compiler = resolve(process.argv[2] ?? 'target/debug/mb');
const root = mkdtempSync(join(tmpdir(), 'bounded-keys-'));
mkdirSync(join(root, 'src'));
try {
  for (const allocator of ['fixed', 'growable'])
    for (const workload of ['stock', 'replay'])
      for (const kind of ['map', 'slots', 'set', 'membership']) {
        const keys = workload === 'stock' ? [101, 202, 303] : [7, 8];
        const size = keys.at(-1) + 1;
        const isSet = kind === 'set' || kind === 'membership';
        const direct = kind === 'slots' || kind === 'membership';
        const init = direct
          ? `var values: array<i32, ${size}> = [0; ${size}];`
          : isSet ? 'var values := IntSet::new();' : 'var values: IntMap<i32> = IntMap::new();';
        const insert = key => direct ? `values[${key}] = 1;`
          : isSet ? `if !values.insert(${key}) { return -1; }`
          : `if !values.try_put(${key}, 1).is_none() { return -1; }`;
        const read = key => direct ? `values[${key}]`
          : isSet ? `(if values.contains(${key}) { 1 } else { 0 })`
          : `values.get_or(${key}, 0)`;
        const update = key => isSet ? '' : direct ? `values[${key}] = values[${key}] + 1;`
          : isSet ? '' : `let next := values.get_or(${key}, 0) + 1; values.put(${key}, next);`;
        const src = `fn main() -> i32 {
          ${init}
          ${keys.map(insert).join('\n')}
          if ${read(0)} != 0 { return -2; }
          loop i in 0u32..200000u32 {
            ${update(keys[0])}
            if ${read(keys[0])} <= 0 || ${read(keys[1])} != 1 { return -3; }
          }
          if ${read(keys[0])} != ${isSet ? 1 : 200001} { return -4; }
          ${keys.map(k => `if ${read(k)} <= 0 { return -5; }`).join('\n')}
          42
        }`;
        writeFileSync(join(root, 'project.toml'), `[package]
name="bounded-keys"
[host.cli]
entry="main::main"
allocator="${allocator}"
${allocator === 'fixed' ? 'fixed_heap_pages=1' : ''}
`);
        writeFileSync(join(root, 'src/main.mb'), src);
        const build = spawnSync(compiler, ['build', '--core', '--strip', '--output', 'bench.wasm'], {cwd:root, encoding:'utf8'});
        if (build.status !== 0) throw Error(build.stderr || build.stdout);
        const wasm = readFileSync(join(root, 'bench.wasm'));
        const mod = new WebAssembly.Module(wasm);
        const run = () => {
          const instance = new WebAssembly.Instance(mod);
          const start = performance.now();
          if (instance.exports.main() !== 42) throw Error('incorrect result');
          return performance.now() - start;
        };
        for (let i=0; i<3; i++) run();
        const samples = Array.from({length:9}, run).sort((a,b) => a-b);
        const observed = new WebAssembly.Instance(new WebAssembly.Module(instrument(wasm, !direct))).exports;
        if (observed.main() !== 42) throw Error('instrumented result');
        console.log(JSON.stringify({allocator, workload, kind, size, median_ms:samples[4],
          counter_note:direct ? 'allocator helper absent or unused; not instrumented' : 'guest reservation helper',
          samples_ms:samples, wasm_bytes:wasm.length, pages:observed.__bench_memory.buffer.byteLength/65536,
          reservation_calls:direct ? null : observed.__bench_calls.value >>> 0,
          requested_bytes:direct ? null : observed.__bench_bytes.value >>> 0, cpu:cpus()[0]?.model, node:process.version}));
      }
} finally { rmSync(root, {recursive:true, force:true}); }
