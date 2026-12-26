// Exercise guest allocation paths. Each measurement uses a fresh Core instance.
import {mkdtempSync,mkdirSync,writeFileSync,readFileSync,rmSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join,resolve} from 'node:path';
import {spawnSync} from 'node:child_process';
import {performance} from 'node:perf_hooks';
import {createHash} from 'node:crypto';
import {instrument} from './wasm-reservations.mjs';
const compilers=process.argv.slice(2);
if(!compilers.length) throw Error('Pass one or more mb paths');
const root=mkdtempSync(join(tmpdir(),'mb-allocator-paths-'));
mkdirSync(join(root,'src'));
const header='type Wide { a: u64, b: u64, c: u64, d: u64 }\n';
const value='Wide { a: 7, b: 11, c: 19, d: 23 }';
try {
 for(const allocator of ['fixed','growable']) for(const path of ['tail','blocker','failure','reuse','owner-failure']) {
  const body=path==='owner-failure' ? `
    var xs: List<string> = List::with_capacity(8193);
    xs.push("kept");
    if ${allocator==='fixed'?'xs.try_reserve(1000000u32)':'xs.try_reserve(4294967295u32)'} { return -8; }
    let expected := "kept";
    if xs.len() != 1 || !xs[0].starts_with(expected.borrow()) { return -9; }
    let old_capacity := xs.capacity();
    if !xs.try_reserve(8194) || xs.capacity() <= old_capacity { return -10; }
  ` : path==='tail'||path==='blocker' ? `
    var xs: List<Wide> = List::with_capacity(2049);
    xs.push(${value});
    ${path==='blocker'?'var blocker: List<u64> = List::with_capacity(1); blocker.push(99u64);':''}
    if !xs.try_reserve(4096) { return -1; }
    if xs.len() != 1 || xs[0].a != 7 || xs.capacity() < 4097 { return -2; }
    ${path==='blocker'?'if blocker[0] != 99 { return -3; }':''}
  ` : path==='failure' ? `
    var xs: List<Wide> = List::with_capacity(2049);
    xs.push(${value});
    if ${allocator==='fixed'?'xs.try_reserve(100000u32)':'xs.try_reserve(4294967295u32)'} { return -4; }
    if xs.len() != 1 || xs[0].a != 7 { return -5; }
    let old_capacity := xs.capacity();
    if !xs.try_reserve(2050) || xs.capacity() <= old_capacity { return -6; }
  ` : `
    var xs: List<Wide> = List::with_capacity(2049);
    xs.push(${value});
    xs.shrink();
    if xs.len() != 1 || xs[0].a != 7 { return -7; }
  `;
  writeFileSync(join(root,'project.toml'),`[package]\nname="allocator-paths"\n[host.cli]\nentry="main::main"\nallocator="${allocator}"\n${allocator==='fixed'?'fixed_heap_pages=8':''}\n`);
  writeFileSync(join(root,'src/main.mb'),header+`fn step() -> i32 { ${body} 0 }
fn main() -> i32 {
 loop i in 0u32..${path==='reuse'?8:1}u32 { let result := step(); if result != 0 { return result; } }
 42
}`);
  for(const compiler of compilers) {
   const start=performance.now();
   const build=spawnSync(resolve(compiler),['build','--core','--strip','--output','bench.wasm'],{cwd:root,encoding:'utf8'});
   const compile_ms=performance.now()-start;
   if(build.status!==0) throw Error(build.stderr||build.stdout);
   const bytes=readFileSync(join(root,'bench.wasm'));
   const observed=new WebAssembly.Instance(new WebAssembly.Module(instrument(bytes,true))).exports;
   const status=observed.main();
   if(status!==42) throw Error('instrumented guest failed '+[compiler,allocator,path,status].join(' '));
   const mod=new WebAssembly.Module(bytes);
   const run=()=>{const instance=new WebAssembly.Instance(mod);const t=performance.now();if(instance.exports.main()!==42) throw Error('guest failed');return performance.now()-t;};
   for(let i=0;i<3;i++) run();
   const samples_ms=Array.from({length:7},run).sort((a,b)=>a-b);
   console.log(JSON.stringify({compiler,allocator,path,compile_ms,bytes:bytes.length,sha256:createHash('sha256').update(bytes).digest('hex'),samples_ms,median_ms:samples_ms[3],pages:observed.__bench_memory.buffer.byteLength/65536,reservation_calls:observed.__bench_calls.value>>>0,requested_bytes:observed.__bench_bytes.value>>>0}));
  }
 }
} finally {rmSync(root,{recursive:true,force:true});}
