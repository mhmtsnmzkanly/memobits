const {chromium} = require("playwright");
const {createServer} = require("node:http");
const {readFileSync} = require("node:fs");
const {join} = require("node:path");
const assert = require("node:assert/strict");

async function main() {
    const files = new Set(["isolated.mjs", "isolated-worker.mjs", "isolated-limits.mjs", "isolated-abi.mjs", "host.mjs"]);
    const [imagePath, descriptorPath, expected] = process.argv.slice(2);
    const server = createServer((req, res) => {
        if (req.url === "/image.wasm" && imagePath) return res.end(readFileSync(imagePath));
        if (req.url === "/image.json" && descriptorPath) return res.end(readFileSync(descriptorPath));
        const name = req.url.slice(1);
        if (!name) return res.end("<!doctype html>");
        if (!files.has(name)) { res.writeHead(404); return res.end(); }
        res.writeHead(200, {"Content-Type": "text/javascript"});
        res.end(readFileSync(join(__dirname, name)));
    });
    await new Promise(resolve => server.listen(0, "127.0.0.1", resolve));
    let browser;
    try {
        browser = await chromium.launch(process.env.CHROMIUM_PATH ? {executablePath: process.env.CHROMIUM_PATH} : {});
        const page = await browser.newPage();
        await page.goto("http://127.0.0.1:" + server.address().port);
        const count = await page.evaluate(async ({image, expected}) => {
            const {runIsolated} = await import("/isolated.mjs");
            const section = (id, data) => [id, data.length, ...data];
            const str = s => [s.length, ...new TextEncoder().encode(s)];
            function fixture(body = [0, 0x41, 42, 11], memory = [1, 1, 1, 2], imports = [], types = [1,0x60,0,1,0x7f]) {
                return new Uint8Array([0,97,115,109,1,0,0,0,
                    ...section(1, types),
                    ...(imports.length ? section(2, imports) : []),
                    ...section(3, [1,0]), ...section(5, memory),
                    ...section(7, [1,...str("main"),0,imports.length ? 1 : 0]),
                    ...section(10, [1,body.length,...body])]);
            }
            async function descriptor(bytes, required = []) {
                const hash = new Uint8Array(await crypto.subtle.digest("SHA-256", bytes));
                return {sha256: [...hash].map(n => n.toString(16).padStart(2,"0")).join(""), required, optional: []};
            }
            let count = 0;
            function check(ok, label) { if (!ok) throw Error(label); count++; }
            async function reject(fn, label) {
                try { await fn(); } catch (e) { check(e.message.includes(label), e.message); return; }
                throw Error("expected " + label);
            }
            async function run(bytes, options) { return runIsolated(bytes, await descriptor(bytes), options); }
            const plain = fixture();
            check((await run(plain)).result === 42, "result");
            await reject(() => run(plain, {moduleBytes: 4}), "module budget");
            await reject(() => run(plain, {memoryPages: 1}), "memory budget");
            await reject(() => run(fixture(undefined, [1,0,1])), "bounded unshared");
            await reject(() => run(fixture(undefined, [1,3,1,2])), "bounded unshared");
            const withTable = [...plain];
            withTable.splice(10 + plain[9], 0, ...section(4, [1,0x70,0,1]));
            await reject(() => run(new Uint8Array(withTable)), "tables unsupported");
            await reject(() => run(fixture([0,0,11])), "unreachable");
            const loop = fixture([0,0x03,0x40,0x0c,0,0x0b,0x41,0,0x0b]);
            await reject(() => run(loop, {timeoutMs: 150}), "timed out");
            const controller = new AbortController();
            const pending = run(loop, {signal: controller.signal});
            setTimeout(() => controller.abort(), 30);
            await reject(() => pending, "cancelled");
            await reject(() => runIsolated(plain, {sha256:"bad", required:[], optional:[]}), "descriptor");
            check((await run(plain)).result === 42, "recovery");
            const grow = fixture([0,0x41,2,0x40,0,0x0b]);
            check((await run(grow)).result === -1, "growth capped");
            check((await run(fixture([0,0x41,1,0x40,0,0x0b]))).result === 1, "growth succeeds");
            await reject(() => run(fixture(undefined, [1,1,1,2], [], [1,0x60,0,1,0x7e])), "main signature");
            await reject(() => run(fixture(undefined, [1,1,1,2], [], [1,0x5f,0])), "non-function type");
            const imp = fixture(undefined, undefined, [1,...str("evil"),...str("fn"),0,0]);
            await reject(() => run(imp), "unsupported import");
            const imports = [1,...str("memobits:console"),...str("write_i32"),0,1];
            await reject(() => run(fixture(undefined, undefined,
                [1,...str("memobits:console"),...str("write_i32"),0,0])), "import signature");
            await reject(() => run(fixture(undefined, undefined,
                [1,...str("memobits:custom"),...str("answer"),0,0])), "unsupported import");
            const output = fixture([0,0x41,42,0x10,0,0x41,42,0x0b],
                undefined, imports, [2,0x60,0,1,0x7f,0x60,1,0x7f,0]);
            const outDescriptor = await descriptor(output, ["console"]);
            await reject(() => runIsolated(output, outDescriptor, {allow:["console"],outputBytes:2}), "output budget");
            check((await runIsolated(output, outDescriptor, {allow:["console"]})).output.includes("Host i32: 42"), "output");
            const OriginalWorker = globalThis.Worker;
            let terminated = false;
            try {
                globalThis.Worker = class {
                    postMessage() { queueMicrotask(() => this.onmessage({data: {type:"result", result:"bad"}})); }
                    terminate() { terminated = true; }
                };
                await reject(() => run(plain), "invalid worker message");
                check(terminated, "malformed message terminates worker");
            } finally { globalThis.Worker = OriginalWorker; }
            if (image) {
                const bytes = await (await fetch("/image.wasm")).arrayBuffer();
                const desc = await (await fetch("/image.json")).json();
                check((await runIsolated(bytes, desc)).result === Number(expected), "image result");
            }
            return count;
        }, {image: Boolean(imagePath && descriptorPath), expected});
        assert(count >= 19);
        console.log("Chromium isolated checks:", count);
    } finally {
        await browser?.close();
        await new Promise(resolve => server.close(resolve));
    }
}
main().catch(error => { console.error(error); process.exitCode = 1; });
