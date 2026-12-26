// Compare the native CLI and Chromium against the same built Core artifact.
const assert = require("node:assert/strict");
const {createHash} = require("node:crypto");
const {readFileSync} = require("node:fs");
const {createServer} = require("node:http");
const {spawnSync} = require("node:child_process");
const {chromium} = require("playwright");

async function main() {
    const root = "target/web";
    const artifact = root + "/pulse.wasm";
    const hash = createHash("sha256").update(readFileSync(artifact)).digest("hex");
    const descriptor = JSON.parse(readFileSync(root + "/pulse.web.json", "utf8"));
    assert.equal(descriptor.sha256, hash);
    const grants = [[], ["monotonic"], ["monotonic", "wall"],
        ["monotonic", "wall", "random"], ["monotonic", "wall", "random", "console"]];
    const native = grants.map(allow => {
        const args = ["run", artifact, ...(allow.length ? ["--allow", allow.join(",")] : [])];
        const run = spawnSync("target/debug/mb", args, {encoding: "utf8"});
        if (run.error) throw run.error;
        return {status: run.status, stdout: run.stdout, stderr: run.stderr};
    });
    const files = new Map([
        ["/host.mjs", ["text/javascript", readFileSync(root + "/host.mjs")]],
        ["/pulse.wasm", ["application/wasm", readFileSync(artifact)]],
        ["/pulse.web.json", ["application/json", readFileSync(root + "/pulse.web.json")]],
    ]);
    const server = createServer((req, res) => {
        if (req.url === "/") return res.end("<!doctype html><title>Parity</title>");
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
        const result = await page.evaluate(async grants => {
            const {launch} = await import("/host.mjs");
            const bytes = await (await fetch("/pulse.wasm")).arrayBuffer();
            const descriptor = await (await fetch("/pulse.web.json")).json();
            const digest = new Uint8Array(await crypto.subtle.digest("SHA-256", bytes));
            const hash = Array.from(digest, n => n.toString(16).padStart(2, "0")).join("");
            const results = [];
            for (const allow of grants) {
                let output = "";
                try {
                    const step = await launch(bytes, descriptor, {allow, write: s => output += s});
                    results.push({value: step(), output});
                } catch (error) {
                    results.push({error: error.message});
                }
            }
            return {hash, results};
        }, grants);
        assert.equal(result.hash, hash);
        assert.deepEqual(result.results, [{error: "missing monotonic"},
            {value: 1, output: ""}, {value: 2, output: ""}, {value: 4, output: ""},
            {value: 42, output: "Host i32: 42\n"}]);
        assert.deepEqual(native[0], {
            status: 1, stdout: "",
            stderr: "error[PE004]: missing required capability 'monotonic'; grant with --allow monotonic\n"
        });
        for (let i = 1; i < native.length; i++) {
            const {value, output} = result.results[i];
            assert.deepEqual(native[i], {
                status: 0, stdout: output + `Result: i32(${value})\n`, stderr: ""
            });
        }
        assert.equal(createHash("sha256").update(readFileSync(artifact)).digest("hex"), hash);
        console.log(JSON.stringify({sha256: hash, native, chromium: result.results}, null, 2));
    } finally {
        await browser?.close();
        await new Promise(resolve => server.close(resolve));
    }
}
main().catch(error => { console.error(error); process.exitCode = 1; });
