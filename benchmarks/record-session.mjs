// With Playwright and Chromium installed, pass the compiled record-session fixture.
// node benchmarks/record-session.mjs /path/to/record.wasm
import { createHash } from 'node:crypto';
import { readFileSync } from 'node:fs';
import { createRequire } from 'node:module';

async function exercise(extended) {
  const { openStateSession } = await import('/list-session.mjs');
  const bytes = new Uint8Array(await (await fetch('/record.wasm')).arrayBuffer());
  const open = () => openStateSession(bytes, { dispose: 'dispose' });
  const rows = 512, steps = 512, output = new Uint32Array(16);
  const modes = ['step', 'update', 'full', 'bounded', 'reuse', 'fixed'];
  const samples = Object.fromEntries(modes.map(mode => [mode, []]));
  const check = (ok, label) => { if (!ok) throw Error(label); };
  let collections;
  if (extended) {
    const load = async path => new Uint8Array(await (await fetch(path)).arrayBuffer());
    const portImage = await load('/port.wasm');
    const port = await openStateSession(portImage, {dispose: 'dispose'});
    const other = await openStateSession(portImage, {dispose: 'dispose'});
    const nested = await openStateSession(await load('/rows.wasm'), {dispose: 'dispose'});
    try {
      port.start('start');
      other.start('start');
      nested.start('sample');
      const pages = port.stats().pages;
      const nestedPages = nested.stats().pages;
      const iterations = 4096;
      for (let i = 0; i < iterations; i++) {
        check(port.update('enqueue', 2, 3) === 1 && port.update('enqueue', 1, 5) === 2, 'Bad queue');
        check(port.update('unload') === 3 && port.query('waiting') === 1, 'Bad FIFO');
        check(port.update('unload') === 5 && port.update('unload') === 0, 'Bad empty queue');
        check(port.query('total', 2) === 3 && port.query('total', 1) === 5, 'Lost totals');
        port.update('enqueue', 3, 7);
        port.step('reset');
        check(port.query('waiting') === 0 && port.query('total', 2) === 0, 'Bad reset');
        nested.step('batch');
      }
      check(other.query('waiting') === 0 && other.query('total', 1) === 0, 'Owners aliased');
      check(port.stats().pages === pages && nested.stats().pages === nestedPages, 'Unexpected growth');
      collections = {iterations, pages, nestedPages, calls:port.stats().calls};
    } finally {
      port.close();
      port.close();
      nested.close();
      other.close();
    }
  }
  const inventory = await openStateSession(bytes, {dispose: 'close_inventory'});
  try {
    inventory.start('inventory', 2.5);
    inventory.update('restock', 6);
    check(inventory.query('value') === 15, 'Bad aligned record');
  } finally { inventory.close(); }
  const shipments = await openStateSession(bytes, {dispose: 'close_shipments'});
  try {
    shipments.start('shipments');
    check(shipments.query('received') === 42, 'Bad shipment root');
  } finally { shipments.close(); }
  const cargo = await openStateSession(bytes, {dispose: 'close_manifest'});
  try {
    cargo.start('manifest');
    for (let i = 0; i < 64; i++) check(cargo.update('dispatch', 7) === 3, 'Bad port total');
    check(cargo.query('cargo_count') === 448, 'Lost shipment records');
  } finally { cargo.close(); }
  const session = await open();
  try {
    session.start('start', rows);
    const stats = () => session.stats();
    let tick = 0, pages;
    // Each mode advances every row by the same delta. Full and bounded reads
    // add a guest preview after each update. Both reuse and fixed retain the JS buffer.
    for (let round = -4; round < 10; round++) {
      for (const mode of round % 2 ? [...modes].reverse() : modes) {
        const count = mode === 'full' ? rows : mode === 'step' || mode === 'update' ? 0 : 16;
        const retained = mode === 'reuse' || mode === 'fixed';
        const before = stats();
        let value, returnedTick;
        const start = performance.now();
        for (let j = 0; j < steps; j++) {
          if (mode === 'step') session.step('step', 3);
          else returnedTick = session.update('update', 3);
          if (mode === 'fixed') value = session.fillInto(output, 'fill', 0);
          else if (mode === 'reuse') value = session.queryInto(output, 'preview', count);
          else if (count) value = session.query('preview', count);
        }
        const elapsed = performance.now() - start;
        if (round >= 0) samples[mode].push(+elapsed.toFixed(4));
        const after = stats();
        check(after.bytesRead - before.bytesRead === steps * count * 4, 'Unexpected list read volume');
        check(after.bytesWritten === before.bytesWritten, 'Unexpected list input');
        check(after.calls - before.calls === steps * (count ? 2 : 1), 'Unexpected guest call count');
        tick += steps;
        if (mode !== 'step') check(returnedTick === tick, 'Incorrect tick');
        if (retained) check(value === count, 'Incorrect reused length');
        const preview = retained ? output : value;
        if (count) check(preview.length === count && preview.every((v, i) => v === i + 3 * tick), 'Bad preview');
        check(session.query('peek', rows - 1) === rows - 1 + 3 * tick, 'Bad final row');
        if (round >= 0) check(after.pages === pages, 'Memory grew after warmup');
      }
      if (round === -1) pages = stats().pages;
    }
    const words = session.query('save');
    check(words.length === rows + 1 && words[0] === tick &&
      words.subarray(1).every((v, i) => v === i + 3 * tick), 'Bad save payload');
    const restored = await open();
    try {
      restored.load('load', words);
      check(restored.stats().bytesWritten === words.byteLength, 'Incorrect load volume');
      const saved = restored.query('save');
      check(saved.length === words.length && saved.every((v, i) => v === words[i]), 'Bad save roundtrip');
      words.fill(0);
      check(restored.update('update', 1) === tick + 1, 'Tick lost on restore');
      check(restored.query('peek', 0) === 3 * tick + 1, 'Bad continuation');
      check(session.query('peek', 0) === 3 * tick, 'Session alias');
    } finally { restored.close(); }
    const medianMs = {};
    for (const mode of modes) {
      const sorted = [...samples[mode]].sort((a, b) => a - b);
      medianMs[mode] = +((sorted[4] + sorted[5]) / 2).toFixed(4);
    }
    const {projectionAllocations} = stats();
    check(projectionAllocations === 1, 'Unexpected fixed buffer allocations');
    return { rows, steps, tick, pages, collections, projectionAllocations, saveBytes: words.byteLength, medianMs, samples };
  } finally { session.close(); }
}

if (![3, 5].includes(process.argv.length)) throw Error('Expected record.wasm [port.wasm rows.wasm]');
const extended = process.argv.length === 5;
const { chromium } = createRequire(import.meta.url)('playwright');
const wasm = readFileSync(process.argv[2]);
const sdk = readFileSync(new URL('../crates/memobits-runner/web/list-session.mjs', import.meta.url));
const files = new Map([
  ['/', ['text/html', '<!doctype html><title>Record session</title>']],
  ['/list-session.mjs', ['text/javascript', sdk]],
  ['/record.wasm', ['application/wasm', wasm]],
  ['/worker.mjs', ['text/javascript', '(' + exercise + ')(' + extended + ').then(result => postMessage(result), e => postMessage({error: String(e)}));']],
]);
const digests = {};
if (extended) {
  for (const [name, path] of [['port', process.argv[3]], ['rows', process.argv[4]]]) {
    const image = readFileSync(path);
    files.set('/' + name + '.wasm', ['application/wasm', image]);
    digests[name] = createHash('sha256').update(image).digest('hex');
  }
}
const browser = await chromium.launch({ args: ['--disable-dev-shm-usage'] });
try {
  const page = await browser.newPage({ serviceWorkers: 'block' });
  const origin = 'http://127.0.0.1';
  await page.context().route('**/*', route => {
    const url = new URL(route.request().url());
    const file = files.get(url.pathname);
    if (url.origin !== origin || !file) return route.abort();
    return route.fulfill({ contentType: file[0], body: file[1], headers: {
      'Cross-Origin-Embedder-Policy': 'require-corp', 'Cross-Origin-Opener-Policy': 'same-origin',
    } });
  });
  await page.goto(origin);
  const main = await page.evaluate(exercise, extended);
  const worker = await page.evaluate(() => new Promise((resolve, reject) => {
    const task = new Worker('/worker.mjs', { type: 'module' });
    const timer = setTimeout(() => finish(Error('Worker timed out')), 30000);
    function finish(error, result) {
      clearTimeout(timer);
      task.terminate();
      if (error) reject(error);
      else resolve(result);
    }
    task.onmessage = ({ data }) => finish(data.error ? Error(data.error) : null, data);
    task.onerror = event => finish(Error(event.message));
  }));
  console.log(JSON.stringify({ chromium: browser.version(), collectionsSHA256:extended ? digests : undefined,
    sha256: createHash('sha256').update(wasm).digest('hex'), main, worker }, null, 2));
} finally { await browser.close(); }
