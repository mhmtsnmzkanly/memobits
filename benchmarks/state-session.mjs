// Run with Playwright and Chromium installed:
// node benchmarks/state-session.mjs path/to/state.wasm
import { readFileSync } from 'node:fs';
import { createHash } from 'node:crypto';
import { createServer } from 'node:http';
import { createRequire } from 'node:module';

const [, , fixture] = process.argv;
if (!fixture || process.argv.length > 3) throw Error('Expected a state fixture');
const { chromium } = createRequire(import.meta.url)('playwright');
const files = new Map([['/', ['text/html', '<!doctype html><title>List session</title>']]]);
const hashes = {};
function serve(url, type, file) {
  const bytes = readFileSync(file);
  files.set(url, [type, bytes]);
  if (type === 'application/wasm') hashes[url] = createHash('sha256').update(bytes).digest('hex');
}
serve('/sdk.mjs', 'text/javascript', new URL('../crates/memobits-runner/web/list-session.mjs', import.meta.url));
serve('/worker.mjs', 'text/javascript', new URL('./state-session/worker.mjs', import.meta.url));
serve('/fixture.wasm', 'application/wasm', fixture);
const server = createServer((req, res) => {
  const file = files.get(req.url);
  if (!file) return res.writeHead(404).end();
  res.writeHead(200, {
    'Content-Type': file[0],
    'Cross-Origin-Opener-Policy': 'same-origin',
    'Cross-Origin-Embedder-Policy': 'require-corp',
  }).end(file[1]);
});
await new Promise((resolve, reject) => server.once('error', reject).listen(0, '127.0.0.1', resolve));
let browser;
try {
  browser = await chromium.launch({ args: ['--disable-dev-shm-usage'] });
  const page = await browser.newPage({ serviceWorkers: 'block' });
  const origin = 'http://127.0.0.1:' + server.address().port;
  await page.route('**/*', route => new URL(route.request().url()).origin === origin ?
    route.continue() : route.abort());
  await page.goto(origin);
  const worker = await page.evaluate(() => new Promise((resolve, reject) => {
    const task = new Worker('/worker.mjs', { type: 'module' });
    const timeout = setTimeout(() => finish(Error('Worker timed out')), 10000);
    function finish(error, stats) {
      clearTimeout(timeout);
      task.terminate();
      if (error) reject(error);
      else resolve(stats);
    }
    let received = false;
    task.onerror = event => finish(Error(event.message || 'Worker failed'));
    task.onmessage = ({data}) => {
      if (received) return finish(null, data);
      if (!(data instanceof Uint32Array) || data.length !== 2 || data[0] !== 15 || data[1] !== 16) {
        return finish(Error('Bad Worker snapshot'));
      }
      received = true;
      data.fill(0);
    };
  }));
  const results = await page.evaluate(async () => {
    const { openListSession } = await import('/sdk.mjs');
    const load = async url => new Uint8Array(await (await fetch(url)).arrayBuffer());
    function equal(actual, expected, label) {
      if (!(actual instanceof Uint32Array) || actual.length !== expected.length ||
          actual.some((v, i) => v !== expected[i])) throw Error('Mismatched ' + label);
    }
    // Only the workload loop is timed. Reset and full verification run outside
    // the measurement. Payload counts exclude ABI metadata and guest-internal work.
    function compare(steps, cases, reset, verify) {
      const rows = Object.entries(cases).map(([mode, [payloadBytesPerStep, run]]) =>
        ({ mode, payloadBytesPerStep, run, samplesMs: [] }));
      for (let i = -4; i < 12; i++) {
        for (const row of i % 2 ? [...rows].reverse() : rows) {
          reset();
          const t = performance.now();
          const value = row.run();
          const ms = performance.now() - t;
          verify(row.mode, value);
          if (i >= 0) row.samplesMs.push(+ms.toFixed(4));
        }
      }
      return rows.map(({ mode, payloadBytesPerStep, samplesMs }) => {
        const sorted = [...samplesMs].sort((a, b) => a - b);
        const medianMs = +((sorted[5] + sorted[6]) / 2).toFixed(4);
        return { mode, steps, payloadBytesPerStep, medianMs, samplesMs };
      });
    }
    const fixture = await load('/fixture.wasm');
    const sizes = [];
    for (const n of [2048, 16384]) {
      const s = await openListSession(fixture);
      try {
        const steps = n === 2048 ? 1024 : 256;
        s.start('start', n);
        const initial = Uint32Array.from({ length: n }, (_, i) => i);
        equal(s.snapshot(), initial, 'initial values');
        const final = initial.map(v => v + steps);
        const bytes = initial.byteLength;
        const reusable = new Uint32Array(n);
        const run = read => {
          let value;
          for (let i = 0; i < steps; i++) {
            s.step('step', 1);
            if (read) value = read();
          }
          return value;
        };
        let before;
        const modes = compare(steps, {
          roundTrip: [2 * bytes, () => run(() => s.restore(s.snapshot()))],
          retained: [0, () => run()],
          full: [bytes, () => run(() => s.snapshot())],
          reuse: [bytes, () => run(() => s.readInto(reusable))],
          range: [64, () => run(() => s.snapshot(n - 16, 16))],
          preview: [64, () => run(() => s.query('preview', 16))],
          peek: [4, () => run(() => s.query('peek', n - 1))],
        }, () => {
          s.restore(initial);
          before = s.stats();
        }, (mode, output) => {
          const after = s.stats();
          const read = { roundTrip: bytes, retained: 0, full: bytes, reuse: bytes, range: 64, preview: 64, peek: 0 }[mode];
          const written = mode === 'roundTrip' ? bytes : 0;
          if (after.bytesRead - before.bytesRead !== read * steps ||
              after.bytesWritten - before.bytesWritten !== written * steps) {
            throw Error('Unexpected list transfer volume in ' + mode);
          }
          equal(s.snapshot(), final, mode);
          if (mode === 'full' || mode === 'reuse') equal(output, final, mode);
          if (mode === 'range') equal(output, final.subarray(n - 16), mode);
          if (mode === 'preview') equal(output, final.subarray(0, 16), mode);
          if (mode === 'peek' && output !== final[n - 1]) throw Error('Mismatched peek');
        });
        sizes.push({ words: n, pages: s.stats().pages, modes });
      } finally { s.close(); }
    }
    return { sizes };
  });
  console.log(JSON.stringify({ chromium: browser.version(), hashes, worker, ...results }, null, 2));
} finally {
  await browser?.close();
  server.close();
}
