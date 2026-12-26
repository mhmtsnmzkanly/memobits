// Verify a single artifact in Chromium on the main thread and in a module worker.
const assert = require("node:assert/strict");
const {createHash} = require("node:crypto");
const {readFileSync} = require("node:fs");
const {createServer} = require("node:http");
const {join} = require("node:path");
const {chromium} = require("playwright");

async function main() {
    const [artifact, expectedText, descriptorPath] = process.argv.slice(2);
    if (!artifact || expectedText === undefined) {
        throw Error("usage: verify-browser.cjs WASM EXPECTED_I32|deny:CAPABILITY [DESCRIPTOR]");
    }
    const expected = expectedText.startsWith("deny:") ? expectedText : Number(expectedText);
    assert(/^deny:[a-z_]+$/.test(expectedText) ||
        (Number.isInteger(expected) && expected >= -2147483648 && expected <= 2147483647));
    const bytes = readFileSync(artifact);
    const sha256 = createHash("sha256").update(bytes).digest("hex");
    // Without a trusted descriptor only capability-free guests are supported.
    const descriptor = descriptorPath ? JSON.parse(readFileSync(descriptorPath, "utf8")) :
        {sha256, required: [], optional: []};
    assert.equal(descriptor.sha256, sha256);
    const files = new Map([
        ["/guest.wasm", ["application/wasm", bytes]],
        ["/guest.json", ["application/json", JSON.stringify(descriptor)]],
        ...["host.mjs", "browser-probe.mjs", "browser-worker.mjs", "contract-test.mjs"].map(name =>
            ["/" + name, ["text/javascript", readFileSync(join(__dirname, name))]]),
    ]);
    const server = createServer((req, res) => {
        if (req.url === "/") return res.end("<!doctype html><title>Core acceptance</title>");
        const file = files.get(req.url);
        if (!file) { res.writeHead(404); return res.end(); }
        res.writeHead(200, {"Content-Type": file[0]});
        res.end(file[1]);
    });
    await new Promise(resolve => server.listen(0, "127.0.0.1", resolve));
    let browser;
    try {
        browser = await chromium.launch(process.env.CHROMIUM_PATH ?
            {executablePath: process.env.CHROMIUM_PATH} : {});
        const page = await browser.newPage();
        await page.goto("http://127.0.0.1:" + server.address().port);
        const result = await page.evaluate(async expected => {
            const bytes = await (await fetch("/guest.wasm")).arrayBuffer();
            const descriptor = await (await fetch("/guest.json")).json();
            const {probe} = await import("/browser-probe.mjs");
            const main = await probe(bytes, descriptor, expected);
            const worker = new Worker("/browser-worker.mjs", {type: "module"});
            try {
                const result = await new Promise((resolve, reject) => {
                    worker.onmessage = ({data}) => data.error ? reject(Error(data.error)) : resolve(data.result);
                    worker.onerror = reject;
                    worker.postMessage({bytes, descriptor, expected}, [bytes]);
                });
                return {main, worker: result};
            } finally { worker.terminate(); }
        }, expected);
        for (const record of [result.main, result.worker]) {
            assert.equal(record.sha256, sha256);
            assert.equal(record.value, expected);
        }
        assert.equal(result.main.output, result.worker.output);
        assert.equal(createHash("sha256").update(readFileSync(artifact)).digest("hex"), sha256);
        console.log(JSON.stringify({artifact, sha256, ...result}, null, 2));
    } finally {
        await browser?.close();
        await new Promise(resolve => server.close(resolve));
    }
}
main().catch(error => { console.error(error); process.exitCode = 1; });
