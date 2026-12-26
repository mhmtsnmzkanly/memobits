const assert = require("node:assert/strict");
const {createHash} = require("node:crypto");
const {readFileSync} = require("node:fs");
const {createServer} = require("node:http");
const {join} = require("node:path");
const {chromium} = require("playwright");

async function main() {
    const [artifact, descriptorPath, expected] = process.argv.slice(2);
    if (!artifact || !descriptorPath || !/^[a-f0-9]{64}$/.test(expected ?? ""))
        throw Error("usage: verify-png.cjs artifact.wasm descriptor.json expected-png-sha256");
    const bytes = readFileSync(artifact);
    const descriptor = JSON.parse(readFileSync(descriptorPath, "utf8"));
    assert.equal(createHash("sha256").update(bytes).digest("hex"), descriptor.sha256);
    const files = new Set(["host.mjs", "png-probe.mjs", "png-worker.mjs"]);
    const server = createServer((req, res) => {
        const name = req.url.slice(1);
        if (!name) return res.end("<!doctype html>");
        if (name === "guest.wasm") {
            res.writeHead(200, {"Content-Type": "application/wasm"});
            return res.end(bytes);
        }
        if (name === "descriptor.json") {
            res.writeHead(200, {"Content-Type": "application/json"});
            return res.end(JSON.stringify(descriptor));
        }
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
        const results = await page.evaluate(async () => {
            const bytes = await (await fetch("/guest.wasm")).arrayBuffer();
            const descriptor = await (await fetch("/descriptor.json")).json();
            const {probePng} = await import("/png-probe.mjs");
            const main = await probePng(bytes, descriptor);
            const worker = new Worker("/png-worker.mjs", {type: "module"});
            try {
                const result = await new Promise((resolve, reject) => {
                    worker.onmessage = ({data}) => data.error ? reject(Error(data.error)) : resolve(data.result);
                    worker.onerror = () => reject(Error("worker failed"));
                    worker.postMessage({bytes, descriptor}, [bytes]);
                });
                return {main, worker: result};
            } finally { worker.terminate(); }
        });
        assert.deepEqual(results.main, results.worker);
        assert.equal(results.main.result, 0);
        assert.equal(results.main.sha256, expected);
        assert.equal(results.main.width, 1);
        assert.equal(results.main.height, 1);
        console.log(JSON.stringify(results, null, 2));
    } finally {
        await browser?.close();
        await new Promise(resolve => server.close(resolve));
    }
}
main().catch(error => { console.error(error); process.exitCode = 1; });
