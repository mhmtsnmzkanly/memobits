// Trusted local fixtures only. Measure main(), including its console callbacks.
const assert = require('node:assert/strict');
const {createHash} = require('node:crypto');
const {readFileSync} = require('node:fs');
const {join} = require('node:path');
const {chromium} = require('playwright');

// This function runs unchanged in the page and in a dedicated Worker.
async function measure({app, binaries, warmup, pairs, batch = 1, reverse = false}) {
    const sides = reverse ? ['after', 'before'] : ['before', 'after'];
    const modules = {};
    const report = {};
    for (const side of sides) {
        const bytes = Uint8Array.from(atob(binaries[side]), c => c.charCodeAt(0));
        const digest = new Uint8Array(await crypto.subtle.digest('SHA-256', bytes));
        const sha256 = Array.from(digest, n => n.toString(16).padStart(2, '0')).join('');
        const module = await WebAssembly.compile(bytes);
        for (const entry of WebAssembly.Module.imports(module)) {
            if (app !== 'pid-robot' || entry.module !== 'memobits:console' ||
                entry.kind !== 'function' || !['write_scalar', 'write_str'].includes(entry.name)) {
                throw Error('unexpected import ' + JSON.stringify(entry));
            }
        }
        modules[side] = module;
        report[side] = {sha256, samples: []};
    }

    const decoder = new TextDecoder('utf-8', {fatal: true, ignoreBOM: true});
    let stdout;
    function sample(side, round) {
        let text = '';
        const consoleImports = {
            write_scalar(value) {
                if (value >= 0xd800 && value <= 0xdfff) throw Error('invalid Unicode scalar');
                text += String.fromCodePoint(value);
            },
            write_str(ptr, length) {
                text += decoder.decode(new Uint8Array(memory.buffer, ptr >>> 0, length >>> 0));
            },
        };
        const {main, __mb_entry_memory_v1: memory} =
            new WebAssembly.Instance(modules[side], {'memobits:console': consoleImports}).exports;
        if (typeof main !== 'function' || main.length !== 0) throw Error('expected main()');
        const pages = () => memory ? memory.buffer.byteLength / 65536 : null;
        const initial = pages();
        const start = performance.now();
        const value = main();
        // The focused stream trial also checks reuse of this fixed heap.
        // Never repeat the stateful console or descriptor-returning apps.
        if (batch > 1) {
            if (app !== 'stream-report') throw Error('unexpected batch request');
            for (let i = 1; i < batch; i++) {
                if (main() !== 42) throw Error('failed stream batch');
            }
        }
        const elapsed = (performance.now() - start) / batch;
        const final = pages();
        if (app === 'stream-report') {
            if (value !== 42) throw Error('expected stream-report i32(42)');
            text += 'Result: i32(42)\n';
        } else {
            if (!Array.isArray(value) || value.length !== 2 || value[1] !== 12 ||
                (value[0] | 0) !== value[0]) throw Error('expected outcome descriptor');
            const outcome = new DataView(memory.buffer, value[0] >>> 0, 12);
            if (outcome.getUint32(0, true) !== 0) throw Error(app + ' returned Err');
            const payload = outcome.getInt32(4, true);
            if (payload !== (app === 'pid-robot' ? 0 : 4)) throw Error(app + ' unexpected payload ' + payload);
            text += 'Result: Ok(i32(' + payload + '))\n';
        }
        stdout ??= text;
        if (stdout !== text) throw Error(app + ' stdout mismatch on ' + side + ' round ' + round);
        const row = report[side];
        row.pages ??= [initial, final];
        if (row.pages[0] !== initial || row.pages[1] !== final) throw Error(app + ' inconsistent pages');
        if (round >= 0) row.samples.push(elapsed);
    }

    for (let round = -warmup; round < pairs; round++) {
        sample(sides[round & 1], round);
        sample(sides[1 - (round & 1)], round);
    }
    for (const side of sides) {
        const sorted = [...report[side].samples].sort((a, b) => a - b);
        const mid = sorted.length / 2;
        report[side].median = (sorted[mid - 1] + sorted[mid]) / 2;
    }
    return {stdout, report};
}

async function measureWorker({code, input}) {
    const url = URL.createObjectURL(new Blob([code], {type: 'text/javascript'}));
    let worker;
    try {
        worker = new Worker(url);
        return await new Promise((resolve, reject) => {
            worker.onmessage = ({data}) => data.error ? reject(Error(data.error)) : resolve(data);
            worker.onerror = e => reject(Error(e.message));
            worker.onmessageerror = () => reject(Error('invalid Worker message'));
            worker.postMessage(input);
        });
    } finally {
        worker?.terminate();
        URL.revokeObjectURL(url);
    }
}

(async () => {
    const dirs = process.argv.slice(2);
    const focused = dirs[0] === '--stream-samples';
    if (focused) dirs.shift();
    if (dirs.length !== 2) throw Error('usage: node app_browser.cjs [--stream-samples] DIR_BEFORE DIR_AFTER');
    const browser = await chromium.launch();
    try {
        const page = await browser.newPage();
        // Provide a secure context for Web Crypto and high-resolution clocks.
        // All navigation is fulfilled locally. No fixture goes over the network.
        await page.route('**/*', route => route.fulfill({
            contentType: 'text/html',
            body: '<!doctype html>',
            headers: {
                'Cross-Origin-Opener-Policy': 'same-origin',
                'Cross-Origin-Embedder-Policy': 'require-corp',
            },
        }));
        await page.goto('https://numerics.invalid/');
        const code = 'onmessage = e => (' + measure.toString() +
            ')(e.data).then(v => postMessage(v), err => postMessage({error: String(err)}))';
        const warmup = focused ? 20 : 3, pairs = focused ? 200 : 10;
        const apps = {};
        for (const app of focused ? ['stream-report'] : ['pid-robot', 'xor-mlp', 'stream-report']) {
            const binaries = {}, hashes = {};
            for (const [i, side] of ['before', 'after'].entries()) {
                const bytes = readFileSync(join(dirs[i], app + '.wasm'));
                hashes[side] = createHash('sha256').update(bytes).digest('hex');
                binaries[side] = bytes.toString('base64');
            }
            const modes = focused ? [[1, false], [1, true], [64, false], [64, true]] : [[1, false]];
            for (const [batch, reverse] of modes) {
                const input = {app, binaries, warmup, pairs, batch, reverse};
                const main = await page.evaluate(measure, input);
                const worker = await page.evaluate(measureWorker, {code, input});
                assert.equal(main.stdout, worker.stdout, app + ' Worker stdout');
                for (const side of ['before', 'after']) {
                    assert.equal(main.report[side].sha256, hashes[side]);
                    assert.equal(worker.report[side].sha256, hashes[side]);
                    assert.deepEqual(main.report[side].pages, worker.report[side].pages);
                }
                const key = focused ? app + '-' + batch + (reverse ? '-reversed' : '') : app;
                apps[key] = {stdout: main.stdout, page: main.report, worker: worker.report};
            }
        }
        console.log(JSON.stringify({version: browser.version(), unit: 'ms', warmup, pairs, apps}));
    } finally {
        await browser.close();
    }
})().catch(error => { console.error(error); process.exitCode = 1; });
