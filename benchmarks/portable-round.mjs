// Reproducible host comparison. See docs/compiler/embedded-hosts.md#comparing-portable-workloads.
import {mkdtempSync, mkdirSync, readFileSync, writeFileSync, rmSync} from 'node:fs';
import {tmpdir, cpus, platform, release} from 'node:os';
import {join, resolve} from 'node:path';
import {execFileSync, spawnSync} from 'node:child_process';
import {createHash} from 'node:crypto';
import {performance} from 'node:perf_hooks';
import {runBrowser} from './portable-browser.mjs';
import {instrument} from './wasm-reservations.mjs';

const [baseArg, finalArg, output] = process.argv.slice(2);
if (!output) throw Error('Usage: node benchmarks/portable-round.mjs BASE_MB FINAL_MB OUTPUT_DIR');
const compilers = {baseline:resolve(baseArg), final:resolve(finalArg)};
const compiler_hashes=Object.fromEntries(Object.entries(compilers).map(([name,path])=>[name,createHash('sha256').update(readFileSync(path)).digest('hex')]));
const out = resolve(output);
mkdirSync(out,{recursive:true});
const scratch = mkdtempSync(join(tmpdir(),'mb-portable-'));
const hash = b => createHash('sha256').update(b).digest('hex');
function command(bin,args,cwd) {
  const start = performance.now();
  const p = spawnSync(bin,args,{cwd,encoding:'utf8',maxBuffer:8*1024*1024});
  if (p.status !== 0) throw Error([bin,...args,p.error,p.stderr,p.stdout].join(' '));
  return {ms:performance.now()-start,stdout:p.stdout};
}
const rows=[];
function record(row) { rows.push(row); }
const cases=[];
try {
  // Pin all workload source to the same revision for both compilers.
  const names=['reading-parser','stock-ledger','event-replay','astar'];
  const archive=execFileSync('git',['archive','738b9f32',...names.map(n=>'examples/apps/'+n)],{maxBuffer:64*1024*1024});
  execFileSync('tar',['-xf','-','-C',scratch],{input:archive});
  for (const name of names) {
    if (process.env.PORTABLE_ONLY && name !== process.env.PORTABLE_ONLY) continue;
    const dir=join(scratch,'examples/apps',name);
    if (name==='astar') {
      const file=join(dir,'src/main.mb');
      const src=readFileSync(file,'utf8').replace('fn main() -> i32 ! Error','fn original_main() -> i32 ! Error');
      writeFileSync(file,src+'\nfn main() -> i32 { match original_main() { Ok(n) => if n == 12 { 42 } else { -1 }, Err(_) => -1 } }\n');
    }
    for (const allocator of ['fixed','growable']) {
      writeFileSync(join(dir,'project.toml'),`[package]\nname="${name}"\n[host.cli]\nentry="main::main"\nallocator="${allocator}"\n${allocator==='fixed' && name==='stock-ledger'?'fixed_heap_pages=1':allocator==='fixed' && name==='event-replay'?'fixed_heap_pages=2':''}\n`);
      for (const [variant,mb] of Object.entries(compilers)) {
        const id=[name,allocator,variant].join('-');
        const core=join(out,id+'.wasm'), component=join(out,id+'.component.wasm');
        const source_samples_ms=[];
        for(let i=0;i<5;i++) {
          const source=command(mb,['run'],dir);
          if (!source.stdout.includes('i32(42)')) throw Error(id+' source '+source.stdout);
          source_samples_ms.push(source.ms);
        }
        record({id,kind:'source',process_samples_ms:source_samples_ms});
        const build=command(mb,['build','--core','--strip','--output',core],dir);
        const bytes=readFileSync(core), sha256=hash(bytes);
        let instrumented, counter_error=null;
        try { instrumented=instrument(bytes,true); }
        catch (error) {
          if (!String(error).includes('Cannot identify allocator reservation helper')) throw error;
          counter_error=String(error);
          instrumented=instrument(bytes,false);
        }
        const observed=new WebAssembly.Instance(new WebAssembly.Module(instrumented)).exports;
        if(observed.main()!==42) throw Error(id+' instrumented result');
        record({id,kind:'core-build',compile_ms:build.ms,bytes:bytes.length,sha256,
          pages:observed.__bench_memory.buffer.byteLength/65536,
          reservation_calls:counter_error ? null : observed.__bench_calls.value>>>0,requested_bytes:counter_error ? null : observed.__bench_bytes.value>>>0,counter_error});
        for (const engine of ['wasmi','wasmtime']) {
          const samples=[];
          for(let i=0;i<5;i++) {
            const r=command(mb,['run',core,'--engine',engine],dir);
            if(!r.stdout.includes('i32(42)')) throw Error(id+' '+engine+' '+r.stdout);
            samples.push(r.ms);
          }
          record({id,kind:engine,sha256,process_samples_ms:samples});
        }
        if(hash(readFileSync(core))!==sha256) throw Error('Core changed');
        const cb=command(mb,['build','--output',component],dir);
        const process_samples_ms=[];
        for(let i=0;i<5;i++) {
          const cr=command(mb,['run',component,'--engine','wasmtime'],dir);
          if(!cr.stdout.includes('i32(42)')) throw Error(id+' component '+cr.stdout);
          process_samples_ms.push(cr.ms);
        }
        record({id,kind:'component',compile_ms:cb.ms,bytes:readFileSync(component).length,
          sha256:hash(readFileSync(component)),process_samples_ms});
        cases.push({id,sha256,bytes:bytes.toString('base64')});
      }
    }
  }
  const cap=join(scratch,'capability');
  mkdirSync(join(cap,'src'),{recursive:true});
  writeFileSync(join(cap,'project.toml'),`[package]\nname="capability"\n[host.cli]\nentry="main::main"\npermissions.required=["console"]\n`);
  writeFileSync(join(cap,'src/main.mb'),'use host::cli::io::write_i32; fn main() -> i32 { write_i32(7); 42 }');
  const capFile=join(cap,'cap.wasm');
  command(compilers.final,['build','--core','--strip','--output',capFile],cap);
  const capBytes=readFileSync(capFile);
  cases.push({id:'console-capability',capability:true,sha256:hash(capBytes),bytes:capBytes.toString('base64')});
  const browser=await runBrowser(cases,scratch);
  for(const row of browser) record(row);
  for(const [name,path] of Object.entries(compilers)) if(hash(readFileSync(path))!==compiler_hashes[name]) throw Error('Compiler changed: '+name);
  writeFileSync(join(out,'results.json'),JSON.stringify({compiler_hashes,environment:{node:process.version,platform:platform(),release:release(),cpu:cpus()[0]?.model},rows},null,2));
} finally { rmSync(scratch,{recursive:true,force:true}); }
