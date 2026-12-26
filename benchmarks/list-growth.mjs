// Compare actual List<Wide> growth paths. Run with node benchmarks/list-growth.mjs /path/to/mb
import { mkdtempSync, mkdirSync, writeFileSync, readFileSync, rmSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join, resolve } from 'node:path';
import { spawnSync } from 'node:child_process';
import { performance } from 'node:perf_hooks';
import { instrument } from './wasm-reservations.mjs';
const compiler = resolve(process.argv[2] ?? 'target/debug/mb');
const root = mkdtempSync(join(tmpdir(),'list-growth-'));
mkdirSync(join(root,'src'));
try {
  for (const allocator of ['fixed','growable']) for (const method of ['push','try_push']) {
    writeFileSync(join(root,'project.toml'), `[package]
name="list-growth"
[host.cli]
entry="main::main"
allocator="${allocator}"
${allocator === 'fixed' ? 'fixed_heap_pages=128' : ''}
`);
    writeFileSync(join(root,'src/main.mb'), `type Wide { a: u64, b: u64, c: u64, d: u64 }
fn main() -> i32 {
  var xs: List<Wide> = [];
  loop i in 0u32..4096u32 {
    ${method === 'push' ? 'xs.push(Wide { a: i as u64, b: 7, c: 11, d: 19 });' :
    'let rejected := xs.try_push(Wide { a: i as u64, b: 7, c: 11, d: 19 }); if !rejected.is_none() { return -1; }'}
  }
  loop i in 0u32..4096u32 {
    if xs[i].a != (i as u64) || xs[i].b != 7 || xs[i].c != 11 || xs[i].d != 19 { return -2; }
  }
  42
}`);
    const build = spawnSync(compiler,['build','--core','--strip','--output','bench.wasm'],{cwd:root,encoding:'utf8'});
    if (build.status !== 0) throw Error(build.stderr || build.stdout);
    const wasm = readFileSync(join(root,'bench.wasm'));
    const module = new WebAssembly.Module(wasm);
    let expectedStatus;
    const run = () => {
      const guest = new WebAssembly.Instance(module).exports;
      const start = performance.now();
      const status = guest.main();
      if (status !== expectedStatus) throw Error('Timed status differs from instrumented status');
      if (status !== 42 && !(allocator === 'fixed' && method === 'try_push' && status === -1)) throw Error('List check failed: '+status);
      return performance.now()-start;
    };
    const observed = new WebAssembly.Instance(new WebAssembly.Module(instrument(wasm,true))).exports;
    const status = observed.main();
    expectedStatus = status;
    if (status !== 42 && !(allocator === 'fixed' && method === 'try_push' && status === -1)) throw Error('Instrumented List check failed: '+status);
    for (let i=0;i<5;i++) run();
    const samples = Array.from({length:11},run).sort((a,b)=>a-b);
    console.log(JSON.stringify({allocator,method,status,median_ms:samples[5], min_ms:samples[0], max_ms:samples[10], samples_ms:samples, wasm_bytes:wasm.length, node:process.version,
      pages:observed.__bench_memory.buffer.byteLength/65536,
      reservation_calls:observed.__bench_calls.value >>> 0,
      requested_bytes:observed.__bench_bytes.value >>> 0}));
  }
} finally { rmSync(root,{recursive:true,force:true}); }
