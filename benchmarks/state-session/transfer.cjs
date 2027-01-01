// Exercise the same trusted adapter in a page and a fresh module Worker.
const {chromium} = require("playwright");
const fs = require("node:fs");
const crypto = require("node:crypto");
const path = require("node:path");
const assert = require("node:assert/strict");

async function sample() {
    const {openListSession} = await import("/sdk.mjs");
    const image = await (await fetch("/fixture.wasm")).arrayBuffer();
    const sha256 = Array.from(new Uint8Array(await crypto.subtle.digest("SHA-256", image)),
        b => b.toString(16).padStart(2, "0")).join("");
    const rows = [];
    for (const n of [1, 16, 256, 4096]) {
        const s = await openListSession(image);
        try {
            s.start("start", n);
            s.step("step", 5);
            const expected = n * (n - 1) / 2 + 5 * n;
            const probe = kind => {
                const before = s.stats();
                const start = performance.now();
                let sum = 0;
                if (kind === "peek") {
                    for (let i = 0; i < n; ++i) sum += s.query("peek", i);
                } else {
                    const data = kind === "preview" ? s.query("preview", n) : s.snapshot();
                    if (data.length !== n) throw Error("Incomplete projection");
                    for (let i = 0; i < n; ++i) sum += data[i];
                    data[0] = 0;
                }
                const ms = performance.now() - start;
                const after = s.stats();
                const calls = after.calls - before.calls;
                const bytes = after.bytesRead - before.bytesRead;
                if (sum !== expected || s.query("peek", 0) !== 5 ||
                    calls !== (kind === "peek" ? n : Number(kind === "preview")) ||
                    bytes !== (kind === "peek" ? 0 : n * 4)) throw Error("Transfer mismatch");
                return {kind, n, calls, bytes, ms, pages:after.pages};
            };
            const kinds = ["peek", "preview", "snapshot"];
            for (let round = -3; round < 12; ++round) {
                for (const kind of round % 2 ? kinds.slice().reverse() : kinds) {
                    const row = probe(kind);
                    if (round >= 0) rows.push(row);
                }
            }
            let rejected = false;
            try { s.snapshot(n, 1); } catch { rejected = true; }
            if (!rejected || s.query("peek", 0) !== 5) throw Error("Bad range handling");
            s.step("resize", 400000);
            if (s.query("peek", 399999) !== 399999) throw Error("Resize failed");
            let trapped = false, retired = false;
            try { s.step("fail", 400000); } catch { trapped = true; }
            try { s.stats(); } catch { retired = true; }
            if (!trapped || !retired) throw Error("Owner retained after trap");
        } finally { s.close(); }
    }
    return {sha256, rows};
}

(async () => {
    const bytes = fs.readFileSync(process.argv[2]);
    const sha256 = crypto.createHash("sha256").update(bytes).digest("hex");
    const resources = new Map([
        ["/", ["text/html", "<!doctype html>"]],
        ["/fixture.wasm", ["application/wasm", bytes]],
        ["/sdk.mjs", ["text/javascript", fs.readFileSync(path.join(__dirname,
            "../../crates/memobits-runner/web/list-session.mjs"))]],
        ["/worker.mjs", ["text/javascript", '(' + sample.toString() +
            ')().then(x=>postMessage(x), e=>postMessage({error:String(e)}))']]
    ]);
    const browser = await chromium.launch();
    try {
        const context = await browser.newContext();
        await context.route("**/*", route => {
            const url = new URL(route.request().url());
            const resource = resources.get(url.pathname);
            if (url.origin !== "https://fixture.invalid" || !resource) return route.abort();
            return route.fulfill({contentType:resource[0], body:resource[1]});
        });
        const page = await context.newPage();
        await page.goto("https://fixture.invalid/");
        const main = await page.evaluate(sample);
        const worker = await page.evaluate(async () => {
            const w = new Worker("/worker.mjs", {type:"module"});
            let timer;
            try {
                return await new Promise((ok, fail) => {
                    timer = setTimeout(() => fail(Error("Worker timeout")), 30000);
                    w.onmessage = e => e.data.error ? fail(Error(e.data.error)) : ok(e.data);
                    w.onerror = e => fail(Error(e.message));
                });
            } finally { clearTimeout(timer); w.terminate(); }
        });
        for (const result of [main, worker]) {
            assert.equal(result.sha256, sha256);
            assert.equal(result.rows.length, 144);
        }
        console.log(JSON.stringify({chromium:browser.version(), main, worker}));
    } finally { await browser.close(); }
})().catch(e => { console.error(e); process.exitCode = 1; });
