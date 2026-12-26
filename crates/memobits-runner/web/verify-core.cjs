// Compare a trusted standalone Core artifact on the CLI and browser.
// Usage: node verify-core.cjs ARTIFACT DESCRIPTOR EXPECTED_I32
const assert = require("node:assert/strict");
const {createHash} = require("node:crypto");
const {readFileSync} = require("node:fs");
const {createServer} = require("node:http");
const {spawnSync} = require("node:child_process");
const {chromium} = require("playwright");

async function main() {
    const [artifact, descriptorPath, expectedText] = process.argv.slice(2);
    if (!artifact || !descriptorPath || expectedText === undefined) {
        throw Error("expected artifact, descriptor and integer");
    }
    const expected = Number(expectedText);
    assert(Number.isInteger(expected) && expected >= -2147483648 && expected <= 2147483647);
    const bytes = readFileSync(artifact);
    const descriptor = readFileSync(descriptorPath);
    const meta = JSON.parse(descriptor);
    const hash = createHash("sha256").update(bytes).digest("hex");
    assert.equal(meta.sha256, hash);
    assert.deepEqual(meta.required, []);
    assert.deepEqual(meta.optional, []);
    const cli = spawnSync("target/debug/mb", ["run", artifact], {encoding: "utf8"});
    if (cli.error) throw cli.error;
    assert.equal(cli.status, 0, cli.stderr);
    assert.equal(cli.stderr, "");
    assert.equal(cli.stdout, `Result: i32(${expected})\n`);
    const files = new Map([
        ["/host.mjs", ["text/javascript", readFileSync("crates/memobits-runner/web/host.mjs")]],
        ["/guest.wasm", ["application/wasm", bytes]],
        ["/guest.json", ["application/json", descriptor]],
    ]);
    const server = createServer((req, res) => {
        if (req.url === "/") return res.end("<!doctype html><title>Core verification</title>");
        const file = files.get(req.url);
        if (!file) { res.writeHead(404); return res.end(); }
        res.writeHead(200, {"Content-Type": file[0]});
        res.end(file[1]);
    });
    await new Promise(resolve => server.listen(0, "127.0.0.1", resolve));
    let browser;
    try {
        browser = await chromium.launch();
        const page = await browser.newPage();
        await page.goto("http://127.0.0.1:" + server.address().port);
        const result = await page.evaluate(async () => {
            const {launch} = await import("/host.mjs");
            const bytes = await (await fetch("/guest.wasm")).arrayBuffer();
            const descriptor = await (await fetch("/guest.json")).json();
            const digest = new Uint8Array(await crypto.subtle.digest("SHA-256", bytes));
            const hash = Array.from(digest, n => n.toString(16).padStart(2, "0")).join("");
            const step = await launch(bytes, descriptor);
            const value = step();
            for (let i = 0; i < 100; i++) {
                if (step() !== value) throw Error("repeated call changed result");
            }
            return {hash, value};
        });
        assert.deepEqual(result, {hash, value: expected});
        assert.equal(createHash("sha256").update(readFileSync(artifact)).digest("hex"), hash);
        console.log(JSON.stringify({artifact, sha256: hash, cli: expected, chromium: result.value}));
    } finally {
        await browser?.close();
        await new Promise(resolve => server.close(resolve));
    }
}
main().catch(error => { console.error(error); process.exitCode = 1; });
