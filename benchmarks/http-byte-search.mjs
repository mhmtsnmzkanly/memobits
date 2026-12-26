// Usage: node benchmarks/http-byte-search.mjs /path/to/mb
// Builds identical corpus harnesses with the old and new HTTP parser.
import { mkdtempSync, mkdirSync, writeFileSync, readFileSync, rmSync } from 'node:fs';
import { tmpdir, cpus } from 'node:os';
import { join, resolve } from 'node:path';
import { execFileSync, spawnSync } from 'node:child_process';
import { performance } from 'node:perf_hooks';
import { createHash } from 'node:crypto';
import { instrument } from './wasm-reservations.mjs';

const compiler = resolve(process.argv[2] ?? 'target/debug/mb');
const root = mkdtempSync(join(tmpdir(), 'http-search-'));
const corpus = [
  ['GET /index.html HTTP/1.1\r\nHost: example.com\r\n\r\n', 0, 11],
  ['POST /api HTTP/1.1\nHost: a\nContent-Length: 4\n\n', 0, 4],
  ['GET / HTTP/1.1\r\nHost:  \texample.com \t \r\n\r\n', 0, 1],
  ['GET / HTTP/1.1\r\nAccept: */*\r\n\r\n', 4, 0],
  ['POST / HTTP/1.1\r\nHost: a\r\nContent-Length: 12x\r\n\r\n', 5, 0],
];
const harness = `use types::{RequestBytes, kind_number};
use parser::parse_request;
fn load(text: borrow string, data: share RequestBytes) -> u32 {
    loop i in 0u32..text.len() { data[i] = text.byte_at(i) ?? 0; }
    text.len()
}
fn check(data: borrow RequestBytes, len: u32, error: u32, path: u32) -> bool {
    match parse_request(data, len) {
        Ok(req) => error == 0 && req.path_len == path,
        Err(e) => error != 0 && kind_number(e.kind.borrow()) == error,
    }
}
fn main() -> i32 {
    ${corpus.map(([s], i) => `var data${i}: RequestBytes = [0; 512];
    let n${i} := load(${JSON.stringify(s)}.borrow(), data${i}.share());`).join('\n    ')}
    if !check(data0.borrow(), 513, 3, 0) { return -1; }
    loop round in 0u32..2000u32 {
        ${corpus.map(([, e, path], i) => `if !check(data${i}.borrow(), n${i}, ${e}, ${path}) { return -2; }`).join('\n        ')}
    }
    42
}
`;
try {
  mkdirSync(join(root, 'src'));
  writeFileSync(join(root, 'src/main.mb'), harness);
  writeFileSync(join(root, 'src/types.mb'), execFileSync('git', ['show', '738b9f32:examples/apps/http11-parser/src/types.mb']));
  for (const allocator of ['fixed', 'growable']) {
    writeFileSync(join(root, 'project.toml'), `[package]
name="http-search"
[host.cli]
entry="main::main"
allocator="${allocator}"
${allocator === 'fixed' ? 'fixed_heap_pages=1' : ''}
`);
    for (const [variant, revision] of [['before', '738b9f32'], ['after', '25d06fda']]) {
      writeFileSync(join(root, 'src/parser.mb'), execFileSync('git', ['show', revision + ':examples/apps/http11-parser/src/parser.mb']));
      const build = spawnSync(compiler, ['build', '--core', '--strip', '--output', 'bench.wasm'], {cwd:root, encoding:'utf8'});
      if (build.status !== 0) throw Error(build.stderr || build.stdout);
      const wasm = readFileSync(join(root, 'bench.wasm'));
      if (process.env.HTTP_PREPARE === '1') { console.log(JSON.stringify({allocator, variant, bytes:wasm.length})); continue; }
      const mod = new WebAssembly.Module(wasm);
      const run = () => {
        const instance = new WebAssembly.Instance(mod);
        const start = performance.now();
        if (instance.exports.main() !== 42) throw Error('Incorrect parser result');
        return performance.now() - start;
      };
      for (let i=0; i<3; i++) run();
      const samples = Array.from({length:9}, run).sort((a,b) => a-b);
      // Count reservation calls in a separate instance. Some allocation-free
      // artifacts omit the helper entirely, in which case counts are unavailable.
      let calls = null, bytes = null;
      try {
        const observed = new WebAssembly.Instance(new WebAssembly.Module(instrument(wasm, true))).exports;
        if (observed.main() !== 42) throw Error('Instrumented parser failed');
        calls = observed.__bench_calls.value >>> 0;
        bytes = observed.__bench_bytes.value >>> 0;
      } catch (e) {
        if (!String(e).includes('Cannot identify allocator reservation helper') && !String(e).includes('Missing globals')) throw e;
      }
      const memoryRun = new WebAssembly.Instance(new WebAssembly.Module(instrument(wasm, false))).exports;
      if (memoryRun.main() !== 42) throw Error('Memory probe failed');
      const memory = memoryRun.__bench_memory;
      console.log(JSON.stringify({allocator, variant, median_ms:samples[4], samples_ms:samples,
        wasm_bytes:wasm.length, pages:memory.buffer.byteLength/65536, reservation_calls:calls,
        requested_bytes:bytes, sha256:createHash('sha256').update(wasm).digest('hex'),
        cpu:cpus()[0]?.model, node:process.version, requests:10000}));
    }
  }
} finally { rmSync(root, {recursive:true, force:true}); }
