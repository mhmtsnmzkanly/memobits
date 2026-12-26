// Compare append and ordered reads, plus linear duplicate checks for unique keys.
// Run with node benchmarks/segments-collections.mjs /path/to/mb.
import { mkdtempSync, mkdirSync, writeFileSync, readFileSync, rmSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join, resolve } from 'node:path';
import { execFileSync } from 'node:child_process';
import { performance } from 'node:perf_hooks';
import { instrument } from './wasm-reservations.mjs';

const compiler = resolve(process.argv[2] ?? 'target/debug/mb');
const storage = readFileSync(new URL('queue-segments.mb', import.meta.url), 'utf8');
const root = mkdtempSync(join(tmpdir(), 'segments-collections-'));
const core = {
  list: ['List<i32> = []', 'xs.push(key);',
    'loop i in 0u32..xs.len() { assert(xs[i] == expected); expected += 1; }'],
  map: ['Map<i32, i32> = Map::new_i32()', 'xs.put(key, key + 1);',
    'assert(xs.visit(fn(k, v) => { assert(k.copy() == expected); expected += 1; v.copy() == expected }));'],
  set: ['Set<i32> = Set::new_i32()', 'assert(xs.insert(key));',
    'assert(xs.visit(fn(k) => { assert(k.copy() == expected); expected += 1; true }));'],
};
function source(kind, variant, n) {
  const map = kind === 'map';
  let [init, insert, check] = core[kind];
  if (variant === 'segments') {
    init = 'Segments<' + (map ? 'Pair' : 'i32') + '> = Segments::new()';
    insert = kind === 'list' ? '' :
      'assert(xs.visit(fn(x) => ' + (map ? 'x.key' : 'x.copy()') + ' != key));';
    insert += 'assert(xs.try_push(' + (map ? 'Pair { key: key, value: key + 1 }' : 'key') + ').is_none());';
    check = map
      ? 'assert(xs.visit(fn(x) => { assert(x.key == expected); expected += 1; x.value == expected }));'
      : 'assert(xs.visit(fn(x) => { assert(x.copy() == expected); expected += 1; true }));';
  }
  return `${variant === 'segments' ? storage : ''}
type Pair { key: i32, value: i32 }
fn main() -> i32 {
    var xs: ${init};
    loop i in 0u32..${n}u32 {
        let key := i as i32;
        ${insert}
    }
    var expected := 0;
    ${check}
    assert(expected == ${n});
    42
}`;
}

try {
  mkdirSync(join(root, 'src'));
  for (const allocator of ['fixed', 'growable']) {
    writeFileSync(join(root, 'project.toml'), `[package]
name="storage"
[host.cli]
entry="main::main"
allocator="${allocator}"
${allocator === 'fixed' ? 'fixed_heap_pages=512' : ''}
`);
    for (const kind of Object.keys(core)) for (const n of [128, 1024, 4096]) {
      for (const variant of ['core', 'segments']) {
        writeFileSync(join(root, 'src/main.mb'), source(kind, variant, n));
        execFileSync(compiler, ['build', '--core', '--strip', '--output', 'bench.wasm'], {cwd:root});
        const wasm = readFileSync(join(root, 'bench.wasm'));
        const module = new WebAssembly.Module(wasm);
        const observed = new WebAssembly.Instance(new WebAssembly.Module(instrument(wasm, true))).exports;
        if (observed.main() !== 42) throw Error('Instrumented check failed');
        const run = () => {
          const guest = new WebAssembly.Instance(module).exports;
          const start = performance.now();
          if (guest.main() !== 42) throw Error('Check failed');
          return performance.now() - start;
        };
        for (let i = 0; i < 5; i++) run();
        const samples = Array.from({length:11}, run).sort((a,b) => a-b);
        console.log(JSON.stringify({allocator, kind, n, variant, median_ms:samples[5], samples_ms:samples,
          pages:observed.__bench_memory.buffer.byteLength / 65536,
          reservation_calls:observed.__bench_calls.value >>> 0,
          requested_bytes:observed.__bench_bytes.value >>> 0, wasm_bytes:wasm.length}));
      }
    }
  }
} finally { rmSync(root, {recursive:true, force:true}); }
