// Run with an optional width/height-prefixed RGBA file.
const fs = require("node:fs");
const {join} = require("node:path");
const {tmpdir} = require("node:os");
const {execFileSync} = require("node:child_process");
const {createServer} = require("node:http");
const {createHash} = require("node:crypto");
const {chromium} = require("playwright");

async function verify() {
    let browser, server;
    const dir = fs.mkdtempSync(join(tmpdir(), "png-worker-"));
    try {
        const target = join(dir, "codec.wasm");
        execFileSync("mb", ["build", "--lib", "--core", "--output", target], {cwd: __dirname});
        const input = process.argv[2] ? fs.readFileSync(process.argv[2]) :
            Buffer.from([0,0,0,1,0,0,0,1,42,21,63,255]);
        const files = new Map([
            ["/", "<!DOCTYPE html>"],
            ["/input", input],
            ["/codec.wasm", fs.readFileSync(target)],
            ["/list-session.mjs", fs.readFileSync(join(__dirname,
                "../../../../crates/memobits-runner/web/list-session.mjs"))],
            ...["codec.mjs", "client.mjs"].map(f => ["/" + f, fs.readFileSync(join(__dirname, f))]),
        ]);
        server = createServer((req, res) => {
            if (!files.has(req.url)) return res.writeHead(404).end();
            const type = req.url === "/" ? "text/html" :
                req.url.endsWith(".mjs") ? "text/javascript" : "application/octet-stream";
            res.writeHead(200, {"Content-Type": type});
            res.end(files.get(req.url));
        });
        await new Promise(resolve => server.listen(0, "127.0.0.1", resolve));
        browser = await chromium.launch(process.env.CHROMIUM_PATH ?
            {executablePath: process.env.CHROMIUM_PATH} : {});
        const page = await browser.newPage();
        await page.goto("http://127.0.0.1:" + server.address().port);
        const results = await page.evaluate(async () => {
            const {convert} = await import("./client.mjs");
            const input = new Uint8Array(await (await fetch("/input")).arrayBuffer());
            async function refusal(job, expected) {
                try { await job; } catch (e) {
                    if (e.message === expected || e.name === expected) return;
                    throw e;
                }
                throw Error("accepted " + expected);
            }
            await refusal(convert("decode", new Uint8Array(10)), "invalid image");
            await refusal(convert("encode", new Uint8Array(2097153)), "invalid request");
            const ctl = new AbortController();
            await refusal(convert("encode", input, {
                signal: ctl.signal, started: () => ctl.abort(),
            }), "AbortError");
            const png = await convert("encode", input);
            const decoded = await convert("decode", png);
            if (decoded.length !== input.length || decoded.some((b, i) => b !== input[i])) {
                throw Error("pixel mismatch");
            }
            return {input: input.length, png: png.length, cancelled: true};
        });
        console.log({chromium: browser.version(), ...results,
            sha256: createHash("sha256").update(files.get("/codec.wasm")).digest("hex")});
    } finally {
        await browser?.close();
        server?.close();
        fs.rmSync(dir, {recursive: true, force: true});
    }
}
verify().catch(error => { console.error(error); process.exitCode = 1; });
