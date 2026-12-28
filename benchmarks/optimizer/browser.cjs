// Trusted local probes only. Compile the same bytes for page and Worker.
const {chromium} = require('playwright');
const {readFileSync, readdirSync} = require('node:fs');
const {join} = require('node:path');
const {createHash} = require('node:crypto');

function measure({modules, batch, scalar}) {
    const instances = modules.map(m => new WebAssembly.Instance(m).exports);
    const memoryName = scalar ? 'measured_memory' : '__mb_entry_memory_v1';
    const pages = instances.map(e => e[memoryName].buffer.byteLength / 65536);
    const samples = [[], []];
    if (pages[0] !== pages[1]) throw Error('page mismatch');
    for (let i = 0; i < 14; i++) {
        for (let j = 0; j < 2; j++) {
            const side = (i + j) % 2;
            const e = instances[side];
            const memory = e[memoryName];
            const t = performance.now();
            for (let k = 0; k < batch; k++) {
                if (scalar) {
                    if (e.main() !== 42) throw Error('expected i32(42)');
                    continue;
                }
                const [ptr, len] = e.main();
                const result = new DataView(memory.buffer, ptr, len);
                if (len !== 12 || result.getUint32(0, true) || result.getInt32(4, true) !== 42)
                    throw Error('expected Ok(42)');
            }
            if (i >= 3) samples[side].push((performance.now() - t) * 1e6 / batch);
            if (memory.buffer.byteLength !== pages[side] * 65536) throw Error('memory grew');
        }
    }
    return {pages: pages[0], samples, ns: samples.map(a => Math.round([...a].sort((a,b) => a-b)[5]))};
}

(async () => {
    const dir = process.argv[2];
    const browser = await chromium.launch();
    try {
        const page = await browser.newPage();
        console.log(browser.version());
        for (const file of readdirSync(dir).filter(f => f.endsWith('.before.wasm')).sort()) {
            const name = file.slice(0, -'.before.wasm'.length);
            const bytes = ['before', 'after'].map(s => readFileSync(join(dir, name+'.'+s+'.wasm')));
            const sha256 = bytes.map(b => createHash('sha256').update(b).digest('hex'));
            const scalar = name === 'measured-scalar';
            const batch = scalar ? 4 : name === 'async' ? 16 : 4096;
            const modules = await page.evaluateHandle(async bins =>
                Promise.all(bins.map(b => WebAssembly.compile(Uint8Array.from(b)))), bytes.map(b => [...b]));
            const main = await page.evaluate(measure, {modules, batch, scalar});
            const worker = await page.evaluate(async ({modules, batch, scalar, code}) => {
                const url = URL.createObjectURL(new Blob([code], {type:'text/javascript'}));
                const w = new Worker(url);
                try {
                    return await new Promise((resolve, reject) => {
                        w.onerror = e => reject(Error(e.message));
                        w.onmessage = e => resolve(e.data);
                        w.postMessage({modules, batch, scalar});
                    });
                } finally {
                    w.terminate();
                    URL.revokeObjectURL(url);
                }
            }, {modules, batch, scalar, code:'onmessage = e => postMessage((' + measure.toString() + ')(e.data))'});
            await modules.dispose();
            if (main.pages !== worker.pages) throw Error('Worker page mismatch');
            console.log(JSON.stringify({name, sha256, batch, main, worker}));
        }
    } finally { await browser.close(); }
})().catch(e => { console.error(e); process.exitCode = 1; });
