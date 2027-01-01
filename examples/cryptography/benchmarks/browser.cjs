// Run the exact Core bytes supplied by run.py on both Chromium threads.
const {readFileSync} = require("node:fs");
const {createServer} = require("node:http");
const {join} = require("node:path");
const {chromium} = require("playwright");

async function main() {
    const job = JSON.parse(readFileSync(0, "utf8"));
    const files = new Map([
        ["/host.mjs", readFileSync(join(__dirname, "../../../crates/memobits-runner/web/host.mjs"))],
        ["/probe.mjs", readFileSync(join(__dirname, "probe.mjs"))],
    ]);
    const jobs = Array.isArray(job) ? job : [job];
    for (const [i, input] of jobs.entries()) {
        input.url = "/guest-" + i + ".wasm";
        files.set(input.url, readFileSync(input.artifact));
    }
    const server = createServer((req, res) => {
        if (req.url === "/") return res.end("<!doctype html><title>Memobits</title>");
        if (!files.has(req.url)) { res.writeHead(404); return res.end(); }
        const type = req.url.endsWith(".mjs") ? "text/javascript" : "application/wasm";
        res.writeHead(200, {"Content-Type": type});
        res.end(files.get(req.url));
    });
    await new Promise(resolve => server.listen(0, "127.0.0.1", resolve));
    let browser;
    try {
        browser = await chromium.launch(process.env.CHROMIUM_PATH ?
            {executablePath: process.env.CHROMIUM_PATH} : {});
        const page = await browser.newPage();
        await page.goto("http://127.0.0.1:" + server.address().port);
        const run = input => page.evaluate(async job => {
            const bytes = await (await fetch(job.url)).arrayBuffer();
            const input = {...job, bytes};
            const results = {};
            if (!job.workerOnly) {
                const {probe} = await import("/probe.mjs");
                results.page = await probe(input);
            }
            if (job.profilePage) return results;
            const worker = new Worker("/probe.mjs", {type: "module"});
            try {
                results.worker = await new Promise((resolve, reject) => {
                    worker.onerror = error => reject(Error(error.message));
                    worker.onmessage = ({data}) => data.error ? reject(Error(data.error)) : resolve(data.result);
                    worker.postMessage(input, [bytes]);
                });
            } finally {
                worker.terminate();
            }
            return results;
        }, input);
        const runs = [];
        for (const input of jobs) {
            if (!input.profilePage) {
                runs.push(await run(input));
                continue;
            }
            if (input.workerOnly) throw Error("CPU samples require a page job");
            const cdp = await page.context().newCDPSession(page);
            try {
                await cdp.send("Profiler.enable");
                await cdp.send("Profiler.start");
                await run(input);
                const {profile} = await cdp.send("Profiler.stop");
                const frames = profile.nodes.filter(n => n.hitCount && n.callFrame.url.startsWith("wasm:"))
                    .map(n => [n.callFrame.functionName, n.hitCount]);
                if (!frames.length) throw Error("No Wasm frames sampled");
                runs.push({frames, samples:profile.samples.length});
            } finally { await cdp.detach(); }
        }
        console.log(JSON.stringify({chromium: browser.version(), ...(Array.isArray(job) ? {runs} : runs[0])}));
    } finally {
        await browser?.close();
        server.close();
    }
}
main().catch(error => { console.error(error); process.exitCode = 1; });
