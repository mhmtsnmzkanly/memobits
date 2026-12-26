// Run after QUEUE_WASM_DIR=... node benchmarks/queue-compare.mjs /path/to/mb.
// Chromium executes the exact emitted Wasm files. Each guest instance is created
// outside the timed interval, matching queue-compare.mjs.
import { mkdtempSync, readFileSync, readdirSync, writeFileSync, rmSync } from 'node:fs';
import { resolve, join } from 'node:path';
import { spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';

if (!process.argv[2]) throw Error('Pass a trusted queue benchmark export directory');
const dir = resolve(process.argv[2]);
const browser = process.env.CHROMIUM ?? 'chromium';
const files = readdirSync(dir).filter(f => f.endsWith('.json') && !f.startsWith('core-baseline-')).sort();
if (!files.length) throw Error('No Wasm manifests found');
const scratch = mkdtempSync(join(dir,'chromium-run-'));
try {
  const cases = files.map(file => {
    const meta = JSON.parse(readFileSync(join(dir,file), 'utf8'));
    const wasm = readFileSync(join(dir,file.replace(/\.json$/, '.wasm')));
    if (createHash('sha256').update(wasm).digest('hex') !== meta.sha256) throw Error('Wasm hash mismatch');
    return {meta, base64:wasm.toString('base64')};
  });
  writeFileSync(join(scratch,'index.html'), '<!doctype html><meta charset="utf-8"><pre id="result"></pre><script src="run.js"></script>');
  writeFileSync(join(scratch,'run.js'), `
    const cases = ${JSON.stringify(cases)};
    const results = cases.map(({meta,base64}) => {
      try {
        const bytes = Uint8Array.from(atob(base64), c => c.charCodeAt(0));
        const module = new WebAssembly.Module(bytes);
        function run() {
          const instance = new WebAssembly.Instance(module);
          const start = performance.now();
          const value = instance.exports.main();
          const elapsed = performance.now() - start;
          if (value !== 42) throw Error('FIFO ' + value);
          return elapsed;
        }
        for (let i=0;i<5;i++) run();
        const samples = Array.from({length:11}, run).sort((a,b)=>a-b);
        return {...meta, samples_ms:samples, median_ms:samples[5], min_ms:samples[0],
          max_ms:samples[10], user_agent:navigator.userAgent};
      } catch (error) { return {...meta,error:String(error)}; }
    });
    document.getElementById('result').textContent = btoa(JSON.stringify(results));
  `);
  // Headless Chromium cannot start its sandbox under a root-only test runner.
  const flags = process.getuid?.() === 0 ? ['--no-sandbox'] : [];
  const result = spawnSync(browser, ['--headless', ...flags, '--disable-gpu',
    '--disable-dev-shm-usage','--no-first-run','--no-default-browser-check',
    '--user-data-dir='+join(scratch,'profile'),'--dump-dom','file://'+join(scratch,'index.html')],
    {encoding:'utf8', maxBuffer:32*1024*1024, timeout:900000});
  const match = result.stdout?.match(/<pre id="result">([A-Za-z0-9+/=]+)<\/pre>/);
  if (result.status !== 0 || !match) throw Error(result.stderr || String(result.error) || 'Chromium produced no result');
  const results = JSON.parse(Buffer.from(match[1], 'base64').toString());
  if (results.length !== files.length) throw Error('Incomplete Chromium run');
  for (const row of results) console.log(JSON.stringify(row));
  if (results.some(row => row.error)) process.exitCode = 1;
} finally {
  rmSync(scratch,{recursive:true,force:true});
}
