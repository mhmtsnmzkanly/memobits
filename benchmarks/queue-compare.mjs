// Usage: node benchmarks/queue-compare.mjs /path/to/baseline/mb [/path/to/candidate/mb]
// Prototype sources are loaded from the directory containing this script.
// Builds identical sources with both compilers. Counters instrument the guest
// reservation helper in a separate instance, outside the timed measurements.
import { mkdtempSync, mkdirSync, writeFileSync, readFileSync, rmSync } from 'node:fs';
import { tmpdir, cpus, release, platform, arch } from 'node:os';
import { join, resolve } from 'node:path';
import { spawnSync } from 'node:child_process';
import { performance } from 'node:perf_hooks';
import { createHash } from 'node:crypto';

import { instrument } from './wasm-reservations.mjs';

const baseline = resolve(process.argv[2] ?? 'target/debug/mb');
const candidate = process.argv[3] ? resolve(process.argv[3]) : baseline;
const variants = [
  { name: 'core-baseline', compiler: baseline, type: 'Queue', prefix: '' },
  { name: 'core-candidate', compiler: candidate, type: 'Queue', prefix: '' },
];
for (const [name, type, file] of [
  ['ring', 'RingQueue', 'queue-ring.mb'], ['stacks', 'StackQueue', 'queue-stacks.mb'],
  ['segments', 'SegQueue', 'queue-segments.mb']
]) {
  variants.push({ name, compiler: candidate, type,
    prefix: readFileSync(new URL(file, import.meta.url), 'utf8') });
}
const root = mkdtempSync(join(tmpdir(), 'queue-compare-'));
mkdirSync(join(root,'src'));
const rounds = 32768;
const environment = {node:process.version, platform:platform(), release:release(), arch:arch(), cpu:cpus()[0]?.model, stack_bytes:1048576};
let failures = 0;
function source(kind, size, shape, variant) {
  const defs = 'type Wide { a: u64, b: u64, c: u64, d: u64 }';
  const value = shape === 'u32' ? 'i' : shape === 'wide' ?
    'Wide { a: i as u64, b: 7, c: 11, d: 19 }' : '"owned:{i}"';
  const check = shape === 'u32' ? 'v != expected' : shape === 'wide' ?
    'v.a != (expected as u64) || v.b != 7 || v.c != 11 || v.d != 19' :
    '!v.starts_with(want) || v.len() != want.len()';
  const type = shape === 'u32' ? 'u32' : shape === 'wide' ? 'Wide' : 'string';
  if (kind === 'reserve') return `${variant.prefix}
${defs}
fn main() -> i32 {
  let q: ${variant.type}<${type}> = ${variant.type}::with_capacity(${size});
  if q.capacity() < ${size} || q.len() != 0 { return -1; }
  42
}
`;
  const push = `let i := next; q.enqueue(${value}); next++;`;
  const pop = `let v := try q.dequeue() else { return -1; }; ${shape === 'string' ? 'let want := "owned:{expected}";' : ''} if ${check} { return -2; } expected++;`;
  let work;
  if (kind === 'cycle') work = `
    loop j in 0u32..n { ${push} }
    loop j in 0u32..${rounds}u32 { ${pop} ${push} }
  `;
  else if (kind === 'burst') work = `
    loop batch in 0u32..${Math.max(4, Math.floor(rounds / size))}u32 {
      loop j in 0u32..n { ${push} }
      loop j in 0u32..n { ${pop} }
    }
  `;
  else work = `loop j in 0u32..n { ${push} } `;
  return `${variant.prefix}
${defs}
fn main() -> i32 {
  let n: u32 = ${size};
  var q: ${variant.type}<${type}> = ${variant.type}::new();
  var next: u32 = 0;
  var expected: u32 = 0;
  ${work}
  loop if expected < next { ${pop} }
  if !q.dequeue().is_none() { return -3; }
  42
}
`;
}
try {
  // A single reserved List<u32> requests exactly 40 bytes from the allocator.
  writeFileSync(join(root,'project.toml'), `[package]
name="queue-counter-check"
[host.cli]
entry="main::main"
allocator="growable"
`);
  writeFileSync(join(root,'src/main.mb'), `fn main() -> i32 {
    let values: List<u32> = List::with_capacity(10);
    if values.capacity() < 10 { return -1; }
    42
  }`);
  const oracleBuild = spawnSync(baseline, ['build','--core','--strip','--output','bench.wasm'], {cwd:root, encoding:'utf8'});
  if (oracleBuild.status !== 0) throw Error(oracleBuild.stderr || oracleBuild.stdout);
  const oracle = new WebAssembly.Instance(new WebAssembly.Module(instrument(readFileSync(join(root,'bench.wasm')),true))).exports;
  if (oracle.main() !== 42 || oracle.__bench_calls.value !== 1 || oracle.__bench_bytes.value !== 40)
    throw Error(`Reservation counter oracle failed: ${oracle.__bench_calls.value}, ${oracle.__bench_bytes.value}`);
  const reserveOnly = process.env.QUEUE_RESERVE_ONLY === '1';
  for (const allocator of reserveOnly ? ['growable'] : ['fixed','growable']) for (const shape of ['u32','wide','string'])
    for (const size of reserveOnly ? [8192] : [3,128,1024,8192])
      for (const kind of reserveOnly ? ['reserve'] : ['cycle','burst','drain']) {
      if (process.env.QUEUE_CASE && ![allocator,shape,String(size),kind].join(',').includes(process.env.QUEUE_CASE)) continue;
      writeFileSync(join(root,'project.toml'), `[package]
name="queue-compare"
[host.cli]
entry="main::main"
allocator="${allocator}"
${allocator === 'fixed' ? 'fixed_heap_pages=512' : ''}
`);
      for (const variant of variants) {
        if (process.env.QUEUE_VARIANTS && !process.env.QUEUE_VARIANTS.split(",").includes(variant.name)) continue;
        const { compiler, name } = variant;
        writeFileSync(join(root,'src/main.mb'), source(kind,size,shape,variant));
        const build = spawnSync(compiler, ['build','--core','--strip','--output','bench.wasm'], {cwd:root, encoding:'utf8'});
        if (build.status !== 0) throw Error(`${name} ${allocator} ${shape} ${size} ${kind}: ${build.stderr || build.stdout}`);
        const wasm = readFileSync(join(root,'bench.wasm'));
        const sha256 = createHash('sha256').update(wasm).digest('hex');
        if (process.env.QUEUE_WASM_DIR) {
          const dir = resolve(process.env.QUEUE_WASM_DIR);
          mkdirSync(dir, {recursive:true});
          const id = [name,allocator,shape,size,kind].join('-');
          writeFileSync(join(dir,id+'.wasm'), wasm);
          writeFileSync(join(dir,id+'.json'), JSON.stringify({variant:name,compiler,allocator,shape,size,kind,sha256,wasm_bytes:wasm.length}));
          if (!process.env.QUEUE_WASM_AND_NODE) continue;
        }
        const module = new WebAssembly.Module(wasm);
        const run = () => { const timed = new WebAssembly.Instance(module).exports; const start = performance.now(); try { const v = timed.main(); if (v !== 42) throw Error(`FIFO ${v}`); return performance.now() - start; } catch (e) { throw Error(`${name} ${allocator} ${shape} ${size} ${kind}: ${e}`); } };
        try {
        for (let i=0;i<5;i++) run();
        const samples=[];
        for (let i=0;i<11;i++) { samples.push(run()); }
        samples.sort((a,b)=>a-b);
        const observed = new WebAssembly.Instance(new WebAssembly.Module(instrument(wasm,true))).exports;
        if (observed.main() !== 42) throw Error('Instrumented FIFO failed');
        console.log(JSON.stringify({variant:name,compiler,allocator,shape,size,kind,sha256, median_ms:samples[5], min_ms:samples[0], max_ms:samples[10], samples_ms:samples, wasm_bytes:wasm.length, environment,
          pages:observed.__bench_memory.buffer.byteLength/65536, reservation_calls:observed.__bench_calls.value >>> 0,
          requested_bytes:observed.__bench_bytes.value >>> 0}));
        } catch (error) {
          const diagnostic = new WebAssembly.Instance(new WebAssembly.Module(instrument(wasm,true))).exports;
          try { diagnostic.main(); } catch {}
          failures++;
          console.log(JSON.stringify({variant:name, compiler, allocator, shape, size, kind, error:String(error), reservation_calls:diagnostic.__bench_calls.value >>> 0, requested_bytes:diagnostic.__bench_bytes.value >>> 0}));
        }
      }
    }
} finally { rmSync(root,{recursive:true,force:true}); }

if (failures) process.exitCode = 1;
