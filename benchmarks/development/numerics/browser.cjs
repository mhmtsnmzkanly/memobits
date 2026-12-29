// Only for trusted, import-free numerics probes. Each realm gets a fresh instance.
const {createHash} = require('node:crypto');
const {readFileSync} = require('node:fs');
const {chromium} = require('playwright');

function run(module) {
    if (WebAssembly.Module.imports(module).length) throw Error('unexpected Wasm imports');
    const {main, __mb_entry_memory_v1: memory} = new WebAssembly.Instance(module).exports;
    if (typeof main !== 'function' || main.length !== 0) throw Error('expected main()');
    const value = main();
    const pages = memory ? memory.buffer.byteLength / 65536 : 0;
    if (Number.isInteger(value) && (value | 0) === value) return {result: String(value), pages};
    if (!memory || !Array.isArray(value) || value.length !== 2 || value[1] !== 12 ||
        !Number.isInteger(value[0]) || (value[0] | 0) !== value[0]) {
        throw Error('expected i32 or Memobits string');
    }
    // Both constructors enforce bounds, including the full 12-byte descriptor.
    const header = new DataView(memory.buffer, value[0] >>> 0, 12);
    const bytes = new Uint8Array(memory.buffer, header.getUint32(0, true), header.getUint32(4, true));
    const result = new TextDecoder('utf-8', {fatal: true, ignoreBOM: true}).decode(bytes);
    return {result, pages};
}

async function runWorker({module, code}) {
    const url = URL.createObjectURL(new Blob([code], {type: 'text/javascript'}));
    let worker;
    try {
        worker = new Worker(url);
        return await new Promise((resolve, reject) => {
            worker.onmessage = event => resolve(event.data);
            worker.onerror = event => reject(Error(event.message));
            worker.onmessageerror = () => reject(Error('invalid Worker message'));
            worker.postMessage(module);
        });
    } finally {
        worker?.terminate();
        URL.revokeObjectURL(url);
    }
}

(async () => {
    const paths = process.argv.slice(2);
    if (!paths.length) throw Error('usage: node browser.cjs PATH...');
    const browser = await chromium.launch();
    try {
        const page = await browser.newPage();
        const code = 'onmessage = e => postMessage((' + run.toString() + ')(e.data))';
        const files = [];
        for (const path of paths) {
            const bytes = readFileSync(path);
            const sha256 = createHash('sha256').update(bytes).digest('hex');
            const module = await page.evaluateHandle(async data =>
                WebAssembly.compile(Uint8Array.from(data)), [...bytes]);
            try {
                const {result, pages} = await page.evaluate(run, module);
                const worker = await page.evaluate(runWorker, {module, code});
                if (pages !== worker.pages) throw Error('Worker page count mismatch for ' + path);
                files.push({sha256, result, worker: worker.result, pages});
            } finally {
                await module.dispose();
            }
        }
        console.log(JSON.stringify({version: browser.version(), files}));
    } finally {
        await browser.close();
    }
})().catch(error => { console.error(error); process.exitCode = 1; });
