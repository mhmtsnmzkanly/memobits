// Chromium lifecycle checks for the trusted record owner, built from benchmarks/record-session.
const { chromium } = require("playwright");
const { createServer } = require("node:http");
const { readFileSync } = require("node:fs");
const { join } = require("node:path");
const assert = require("node:assert/strict");

async function main() {
    const [artifact, web = __dirname] = process.argv.slice(2);
    const files = new Map([
        ["/", ["text/html", "<!doctype html>"]],
        ["/owner.wasm", ["application/wasm", readFileSync(artifact)]],
        ...["worker-session.mjs", "state-worker.mjs", "list-session.mjs"].map(name =>
            ["/" + name, ["text/javascript", readFileSync(join(web, name))]]),
    ]);
    const server = createServer((req, res) => {
        const file = files.get(req.url);
        if (!file) return res.writeHead(404).end();
        res.writeHead(200, { "Content-Type": file[0] }).end(file[1]);
    });
    await new Promise(resolve => server.listen(0, "127.0.0.1", resolve));
    let browser;
    try {
        browser = await chromium.launch();
        const page = await browser.newPage();
        const errors = [];
        page.on("pageerror", e => errors.push(e.message));
        await page.goto("http://127.0.0.1:" + server.address().port);
        const result = await page.evaluate(async () => {
            const { openWorkerSession } = await import("/worker-session.mjs");
            const bytes = new Uint8Array(await (await fetch("/owner.wasm")).arrayBuffer());
            const check = (ok, message) => { if (!ok) throw Error(message); };
            async function rejects(pending, pattern) {
                try { await pending; } catch (e) {
                    check(pattern.test(String(e)), String(e));
                    return;
                }
                throw Error("expected rejection " + pattern);
            }
            let last, started = 0, terminated = 0, stall = false;
            const active = new Set();
            window.Worker = class extends Worker {
                constructor(...args) {
                    super(...args);
                    started++;
                    last = this;
                    active.add(this);
                }
                postMessage(...args) {
                    // Withhold the initial turn deterministically for the deadline case.
                    if (!stall) super.postMessage(...args);
                }
                terminate() {
                    check(active.delete(this), "terminated twice");
                    terminated++;
                    super.terminate();
                }
            };
            const open = options => openWorkerSession(bytes, { dispose: "dispose", ...options });
            const aborted = AbortSignal.abort();
            await rejects(open({ signal: aborted }), /AbortError/);
            check(!started, "pre-abort started a worker");
            await rejects(open({ dispose: "missing" }), /dispose|dispos|missing|export/i);
            check(!active.size, "failed initialization leaked a worker");
            stall = true;
            await rejects(open({ timeoutMs: 50 }), /TimeoutError/);
            stall = false;
            check(!active.size, "deadline leaked a worker");

            const controller = new AbortController();
            const old = await open({ signal: controller.signal });
            const stale = last;
            const pending = old.start("start", 3);
            const busy = old.stats();
            controller.abort();
            await Promise.all([rejects(pending, /AbortError/), rejects(busy, /busy/)]);
            await old.close();
            check(!active.size, "abort leaked a worker");

            const healthy = await open();
            await healthy.start("start", 4);
            const next = healthy.query("peek", 3);
            // Deliver a synthetic late reply through the old listener after cancellation.
            stale.dispatchEvent(new MessageEvent("message", { data: { ok: true, value: 99 } }));
            check(await next === 3, "stale reply crossed owners");
            await rejects(old.stats(), /closed/);
            const stats = await healthy.stats();
            check(stats.pages > 0, "missing guest memory stats");
            await healthy.close();
            await healthy.close();
            await rejects(healthy.stats(), /closed/);

            const trapped = await open();
            await trapped.start("start", 1);
            await rejects(trapped.query("peek", 1), /trap|unreachable|bounds|RuntimeError/i);
            await rejects(trapped.stats(), /closed/);
            await trapped.close();
            const state = await open({maxBytes: 4096});
            await state.start("start", 32);
            await state.step("step", 3);
            check(await state.update("update", 2) === 2, "update tick");
            const backing = new Uint32Array(1000000).fill(0xdeadbeef);
            const dest = backing.subarray(10, 50);
            const t0 = performance.now();
            check(await state.queryInto(dest, "preview", 8) === 8, "query count");
            check(dest[0] === 5 && dest[7] === 12 && dest[8] === 0xdeadbeef &&
                backing[9] === 0xdeadbeef, "query subview");
            check(await state.fillInto(dest, "fill", 3) === 16, "fill count");
            check(dest[0] === 8 && dest[15] === 23 && dest[16] === 0xdeadbeef, "fill subview");
            const projectionMs = performance.now() - t0;
            const saved = await state.query("save");
            const stats2 = await state.stats();
            check(saved.length === 33 && stats2.bytesRead > 0, "save and stats");
            if (typeof SharedArrayBuffer !== "undefined") {
                await rejects(state.load("load", new Uint32Array(new SharedArrayBuffer(4))), /TypeError/);
            }
            const detached = new Uint32Array(1);
            structuredClone(detached.buffer, {transfer: [detached.buffer]});
            await rejects(state.load("load", detached), /TypeError/);
            await state.close();
            const restored = await open({maxBytes: 4096});
            const source = new Uint32Array(saved.length + 4);
            source.set(saved, 2);
            await restored.load("load", source.subarray(2, 2 + saved.length));
            check(source.byteLength > 0 && source[0] === 0, "load detached caller");
            check(await restored.query("peek", 7) === 12, "restore projection");
            const restoredStats = await restored.stats();
            check(restoredStats.bytesWritten === saved.byteLength, "load byte accounting");
            await restored.close();
            const invalid = await open();
            await invalid.start("start", 2);
            await rejects(invalid.step("fail", 20), /trap|unreachable|bounds|RuntimeError/i);
            await rejects(invalid.stats(), /closed/);
            const tooSmall = await open();
            await tooSmall.start("start", 32);
            const small = new Uint32Array(2).fill(99);
            await rejects(tooSmall.queryInto(small, "preview", 8), /too small/);
            check(small.every(x => x === 99), "partial write");
            await tooSmall.close();
            const badQuery = await open();
            await badQuery.start("start", 2);
            const scalarDest = new Uint32Array(2).fill(99);
            await rejects(badQuery.queryInto(scalarDest, "peek", 2), /signature|argument/i);
            check(scalarDest.every(x => x === 99), "invalid query wrote destination");
            await rejects(badQuery.stats(), /closed/);
            const badQueryType = await open();
            await badQueryType.start("start", 2);
            const floatDest = new Float64Array(2).fill(99);
            await rejects(badQueryType.queryInto(floatDest, "preview", 2), /signature|argument/i);
            check(floatDest.every(x => x === 99), "wrong query type wrote destination");
            await rejects(badQueryType.stats(), /closed/);
            const badFill = await open();
            await badFill.start("start", 32);
            const wrongType = new Float64Array(16).fill(99);
            await rejects(badFill.fillInto(wrongType, "fill", 0), /projection|capacity/i);
            check(wrongType.every(x => x === 99), "invalid fill wrote destination");
            await rejects(badFill.stats(), /closed/);
            const invalidCount = await open();
            await invalidCount.start("start", 32);
            const untouched = new Uint32Array(16).fill(99);
            await rejects(invalidCount.fillInto(untouched, "invalid_count"), /projection length/i);
            check(untouched.every(x => x === 99), "invalid count wrote destination");
            await rejects(invalidCount.stats(), /closed/);
            check(active.size === 0 && started === terminated, "worker leak");
            return { started, terminated, pages: stats.pages, projectionMs, bytesRead: stats2.bytesRead, bytesWritten: restoredStats.bytesWritten };
        });
        assert.deepEqual(errors, []);
        console.log(result);
    } finally {
        await browser?.close();
        server.close();
    }
}
main().catch(e => { console.error(e); process.exitCode = 1; });
