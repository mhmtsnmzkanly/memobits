// Only for the trusted, import-free portable-collections probe.
const assert = require('node:assert/strict');
const {readFileSync} = require('node:fs');
const {createHash} = require('node:crypto');
const {chromium} = require('playwright');

function exercise(module) {
    const e = new WebAssembly.Instance(module).exports;
    const memory = e.__mb_entry_memory_v1;
    const initial = memory.buffer.byteLength;
    for (let i = 0; i < 4096; i++) {
        const [ptr, size] = e.main();
        const view = new DataView(memory.buffer, ptr, size);
        if (size !== 12 || view.getUint32(0, true) !== 0 || view.getInt32(4, true) !== 42) {
            throw Error('expected Ok(42) at iteration ' + i);
        }
    }
    if (initial !== memory.buffer.byteLength) throw Error('fixed memory changed');
    return {calls:4096, pages:initial / 65536};
}

(async () => {
    const bytes = readFileSync(process.argv[2]);
    const sha256 = createHash('sha256').update(bytes).digest('hex');
    const browser = await chromium.launch();
    try {
        const page = await browser.newPage();
        const module = await page.evaluateHandle(async data =>
            WebAssembly.compile(Uint8Array.from(data)), [...bytes]);
        const main = await page.evaluate(exercise, module);
        const worker = await page.evaluate(async ({module, code}) => {
            const url = URL.createObjectURL(new Blob([code], {type:'text/javascript'}));
            const w = new Worker(url);
            try {
                return await new Promise((resolve, reject) => {
                    w.onmessage = e => resolve(e.data);
                    w.onerror = e => reject(Error(e.message));
                    w.postMessage(module);
                });
            } finally {
                w.terminate();
                URL.revokeObjectURL(url);
            }
        }, {module, code:'onmessage = e => postMessage((' + exercise.toString() + ')(e.data))'});
        assert.deepEqual(main, worker);
        console.log(JSON.stringify({sha256, chromium:browser.version(), main, worker}));
    } finally {
        await browser.close();
    }
})().catch(error => { console.error(error); process.exitCode = 1; });
