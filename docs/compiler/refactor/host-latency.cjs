// Full browser sessions and intervals between completed inventory turns.
const { chromium } = require("playwright");
(async () => {
    const base = process.argv[2];
    if (!base || new URL(base).hostname !== "127.0.0.1") throw Error("loopback URL required");
    const browser = await chromium.launch();
    try {
        const page = await browser.newPage();
        await page.route("**/*", r => new URL(r.request().url()).origin === new URL(base).origin
            ? r.continue() : r.abort());
        await page.goto(base + "blank.html");
        const results = await page.evaluate(async () => {
            const { start } = await import("./session.mjs");
            const bytes = await (await fetch("./app.wasm")).arrayBuffer();
            const descriptor = await (await fetch("./app.web.json")).json();
            const policy = await (await fetch("./policy.json")).json();
            policy.origins = [location.origin];
            policy.endpoints = { "1": new URL("./stock.txt", location.href).href };
            const summary = samples => {
                const sorted = [...samples].sort((a, b) => a - b);
                return { p50Ms: sorted[14], p95Ms: sorted[28], samples };
            };
            const results = {};
            for (const worker of [false, true]) {
                const times = [], reads = [];
                for (let i = 0; i < 35; i++) {
                    const turns = [];
                    let resolve, reject;
                    const done = new Promise((a, b) => { resolve = a; reject = b; });
                    const timer = setTimeout(() => reject(Error("timeout")), 10000);
                    let app;
                    try {
                        const t = performance.now();
                        app = await start(bytes, descriptor, document.body, policy, {
                            worker,
                            onError: reject,
                            onResult(n) {
                                turns.push(performance.now());
                                if (n !== 0) resolve(n);
                            },
                        });
                        if (await done !== 42 || turns.length !== 5) throw Error("unexpected inventory turns");
                        if (i >= 5) {
                            times.push(turns[4] - t);
                            reads.push(turns[4] - turns[3]);
                        }
                    } finally {
                        clearTimeout(timer);
                        app?.close();
                    }
                }
                results[worker ? "worker" : "page"] = { session: summary(times), read: summary(reads) };
            }
            return results;
        });
        console.log(JSON.stringify({ chromium: browser.version(), results }));
    } finally {
        await browser.close();
    }
})().catch(e => { console.error(e); process.exitCode = 1; });
