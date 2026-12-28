// Exercise the same trusted module on two independent browser event loops.
const { chromium } = require("playwright");
const { readFileSync } = require("node:fs");
const { createHash } = require("node:crypto");
const assert = require("node:assert/strict");

async function run({ sdk, jobs, bytes }) {
    const jobsUrl = URL.createObjectURL(new Blob([jobs], {type: "text/javascript"}));
    const url = URL.createObjectURL(new Blob([sdk], {type: "text/javascript"}));
    try {
        const { openStateSession } = await import(url);
        const { exercise } = await import(jobsUrl);
        const tasks = await exercise(openStateSession, new Uint8Array(bytes));
        const app = await openStateSession(new Uint8Array(bytes), {dispose: "dispose"});
        try {
            app.start("start");
            const pages = app.stats().pages;
            let delay = app.update("advance", 0, 0);
            let turns = 0;
            while (delay === 1 && turns < 16) {
                await new Promise(resolve => setTimeout(resolve, 0));
                turns++;
                delay = app.update("advance", 0, 0);
            }
            if (!turns) throw Error("no cooperative yield");
            if (delay !== 4 || app.update("advance", 2, 99) !== 2) throw Error("pending");
            await new Promise(resolve => setTimeout(resolve, delay));
            const result = app.update("advance", 1, 38);
            if (result !== 42 || app.update("advance", 1, 38) !== 0) throw Error("completion");
            if (pages !== app.stats().pages) throw Error("growth");
            return {result, pages, turns, tasks};
        } finally { app.close(); }
    } finally { URL.revokeObjectURL(jobsUrl); URL.revokeObjectURL(url); }
}

(async () => {
    const wasm = readFileSync(process.argv[2]);
    const sdk = readFileSync("crates/memobits-runner/web/list-session.mjs", "utf8");
    const jobs = readFileSync(__dirname + "/jobs.mjs", "utf8");
    assert.equal(WebAssembly.Module.imports(new WebAssembly.Module(wasm)).length, 0);
    const input = {sdk, jobs, bytes: [...wasm]};
    const browser = await chromium.launch();
    try {
        const page = await browser.newPage();
        const main = await page.evaluate(run, input);
        const worker = await page.evaluate(async ({source, input}) => {
            const url = URL.createObjectURL(new Blob([source], {type: "text/javascript"}));
            const w = new Worker(url);
            try {
                return await new Promise((resolve, reject) => {
                    const timeout = setTimeout(() => reject(Error("timeout")), 5000);
                    w.onmessage = e => { clearTimeout(timeout); resolve(e.data); };
                    w.onerror = e => reject(Error(e.message));
                    w.postMessage(input);
                });
            } finally { w.terminate(); URL.revokeObjectURL(url); }
        }, {source: run.toString() + "\nonmessage=e=>run(e.data).then(r=>postMessage(r)).catch(e=>postMessage(String(e)))", input});
        assert.deepEqual(main, worker);
        console.log(JSON.stringify({sha256: createHash("sha256").update(wasm).digest("hex"), main, worker}));
    } finally { await browser.close(); }
})().catch(error => { console.error(error); process.exitCode = 1; });
