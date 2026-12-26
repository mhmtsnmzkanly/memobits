// Check repeated fixed-heap refusal and growth. Keep the total requested
// bytes below 2^32, the width of the instrumentation counter.
import {mkdtempSync,mkdirSync,writeFileSync,readFileSync,rmSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join,resolve} from 'node:path';
import {spawnSync} from 'node:child_process';
import {createHash} from 'node:crypto';
import {instrument} from './wasm-reservations.mjs';
const root=mkdtempSync(join(tmpdir(),'mb-fragmentation-'));
mkdirSync(join(root,'src'));
try {
 writeFileSync(join(root,'project.toml'),`[package]
name="fragmentation"
[host.cli]
entry="main::main"
allocator="fixed"
fixed_heap_pages=8
`);
 writeFileSync(join(root,'src/main.mb'),`type Wide { a: u64, b: u64, c: u64, d: u64 }
fn step() -> i32 {
 var xs: List<Wide> = [];
 if !xs.try_reserve(2049) { return 1; }
 if xs.capacity() < 2049 { return -1; }
 xs.push(Wide { a: 7, b: 11, c: 19, d: 23 });
 let old := xs.capacity();
 if xs.try_reserve(100000) { return -2; }
 if xs.len() != 1 || xs.capacity() != old || xs[0].a != 7 || xs[0].d != 23 { return -3; }
 if !xs.try_reserve(4096) {
   if xs.len() != 1 || xs.capacity() != old || xs[0].a != 7 || xs[0].d != 23 { return -4; }
   return 2;
 }
 if xs.capacity() < 4097 || xs.len() != 1 || xs[0].a != 7 || xs[0].d != 23 { return -5; }
 0
}
fn main() -> i32 {
 loop i in 0u32..1024u32 {
   let status := step();
   if status < 0 { return status; }
   if status != 0 { return (i as i32) * 10 + status; }
 }
 10240
}
`);
 for(const compiler of process.argv.slice(2)) {
   const p=spawnSync(resolve(compiler),['build','--core','--strip','--output','bench.wasm'],{cwd:root,encoding:'utf8'});
   if(p.status!==0) throw Error(p.error?.message || p.stderr || p.stdout || 'Build failed');
   const bytes=readFileSync(join(root,'bench.wasm'));
   const x=new WebAssembly.Instance(new WebAssembly.Module(instrument(bytes,true))).exports;
   const plain=new WebAssembly.Instance(new WebAssembly.Module(bytes)).exports.main();
   const status=x.main();
   if(plain!==status) throw Error('Instrumentation mismatch '+[plain,status]);
   if(status<0 || status>10240) throw Error('Integrity check failed '+status);
   const completed=status===10240?1024:Math.floor(status/10);
   const stage=status===10240?'none':status%10===1?'initial':'growth';
   if(stage==='none' && status!==10240 || stage!=='none' && ![1,2].includes(status%10))
     throw Error('Unexpected status '+status);
   console.log(JSON.stringify({compiler,sha256:createHash('sha256').update(bytes).digest('hex'),
     completed_iterations:completed,first_refusal_iteration_zero_based:stage==='none'?null:completed,
     refusal_stage:stage,oversized_refusals_verified:completed+(stage==='growth'?1:0),
     growth_refusal_contents_verified:stage==='growth',successful_growths:completed,
     pages:x.__bench_memory.buffer.byteLength/65536,reservation_calls:x.__bench_calls.value>>>0,
     requested_bytes:x.__bench_bytes.value>>>0}));
 }
} finally {rmSync(root,{recursive:true,force:true});}
