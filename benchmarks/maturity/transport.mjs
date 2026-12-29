// NODE_PATH=/path/to/playwright/node_modules node benchmarks/maturity/transport.mjs fixture.wasm [sdk-directory]
import {readFileSync} from "node:fs";
import {join, resolve} from "node:path";
import {createHash} from "node:crypto";
import {createServer} from "node:http";
import {createRequire} from "node:module";
import {fileURLToPath} from "node:url";

const [fixture, directory = fileURLToPath(new URL("../../crates/memobits-runner/web", import.meta.url))] = process.argv.slice(2);
if (!fixture || process.argv.length > 4) throw Error("Expected fixture.wasm [sdk-directory]");
const {chromium} = createRequire(import.meta.url)("playwright");
const image = readFileSync(fixture);
const files = new Map([
    ["/", ["text/html", "<!doctype html><title>State transport</title>"]],
    ["/fixture.wasm", ["application/wasm", image]],
    ...["list-session.mjs", "worker-session.mjs", "state-worker.mjs"].map(name =>
        ["/" + name, ["text/javascript", readFileSync(join(resolve(directory), name))]]),
]);
const server = createServer((req, res) => {
    const file = files.get(req.url);
    if (!file) return res.writeHead(404).end();
    res.writeHead(200, {"Content-Type": file[0]}).end(file[1]);
});
await new Promise(resolve => server.listen(0, "127.0.0.1", resolve));
let browser;
try {
    browser = await chromium.launch({args: ["--disable-dev-shm-usage"]});
    const page = await browser.newPage({serviceWorkers: "block"});
    const origin = "http://127.0.0.1:" + server.address().port;
    await page.route("**/*", route => new URL(route.request().url()).origin === origin ? route.continue() : route.abort());
    await page.goto(origin);
    const results = await page.evaluate(async () => {
        const {openStateSession} = await import("/list-session.mjs");
        const {openWorkerSession} = await import("/worker-session.mjs");
        const bytes = new Uint8Array(await (await fetch("/fixture.wasm")).arrayBuffer());
        const options = {dispose: "dispose"};
        const check = (condition, label) => { if (!condition) throw Error(label); };
        const rows = [];
        for (const n of [128, 2048, 16384]) {
            for (const mode of ["snapshot-reopen", "query-into", "fill-into", "whole-query", "single-updates", "batch-update"]) {
                for (const transport of ["direct", "worker"]) {
                    const worker = transport === "worker";
                    const open = () => (worker ? openWorkerSession : openStateSession)(bytes, options);
                    const samples = [];
                    let guestRead = 0, guestWritten = 0, messagePayload = 0;
                    for (let sample = -3; sample < 15; sample++) {
                        let s = await open();
                        try {
                            await s.start("start", n);
                            const before = await s.stats();
                            const dest = new Uint32Array(16);
                            let result, saved;
                            const start = performance.now();
                            // Direct calls are synchronous. Worker calls await each message.
                            if (mode === "snapshot-reopen") {
                                saved = worker ? await s.query("save") : s.query("save");
                                if (worker) await s.close(); else s.close();
                                s = await open();
                                if (worker) await s.load("load", saved); else s.load("load", saved);
                                result = worker ? await s.query("peek", n - 1) : s.query("peek", n - 1);
                            } else if (worker) {
                                if (mode === "query-into") result = await s.queryInto(dest, "preview", 16);
                                if (mode === "fill-into") result = await s.fillInto(dest, "fill", 0);
                                if (mode === "whole-query") result = await s.query("save");
                                if (mode === "single-updates") for (let i = 0; i < 8; i++) result = await s.update("update", 1);
                                if (mode === "batch-update") result = await s.update("update", 8);
                            } else {
                                if (mode === "query-into") result = s.queryInto(dest, "preview", 16);
                                if (mode === "fill-into") result = s.fillInto(dest, "fill", 0);
                                if (mode === "whole-query") result = s.query("save");
                                if (mode === "single-updates") for (let i = 0; i < 8; i++) result = s.update("update", 1);
                                if (mode === "batch-update") result = s.update("update", 8);
                            }
                            const elapsed = performance.now() - start;
                            const after = await s.stats();
                            const read = mode === "snapshot-reopen" ? (n + 1) * 4 :
                                mode === "whole-query" ? (n + 1) * 4 :
                                ["query-into", "fill-into"].includes(mode) ? 64 : 0;
                            const written = mode === "snapshot-reopen" ? (n + 1) * 4 : 0;
                            check(after.bytesRead - (mode === "snapshot-reopen" ? 0 : before.bytesRead) ===
                                (mode === "snapshot-reopen" ? 0 : read), "read accounting");
                            check(after.bytesWritten - (mode === "snapshot-reopen" ? 0 : before.bytesWritten) === written, "write accounting");
                            if (mode === "snapshot-reopen") {
                                check(result === n - 1 && saved[0] === 0 && saved[n] === n - 1, "reopen");
                                if (worker) await s.update("update", 1); else s.update("update", 1);
                                check((worker ? await s.query("peek", n - 1) : s.query("peek", n - 1)) === n, "next value");
                            } else if (mode === "whole-query") {
                                check(result.length === n + 1 && result[n] === n - 1, "whole");
                            } else if (mode.endsWith("-into")) {
                                check(result === 16 && dest.every((v, i) => v === i), "projection");
                            } else {
                                check(result === (mode === "single-updates" ? 8 : 1), "tick");
                                check((worker ? await s.query("peek", n - 1) : s.query("peek", n - 1)) === n + 7, "update");
                            }
                            if (sample >= 0) samples.push(elapsed);
                            guestRead = read;
                            guestWritten = written;
                            // Typed payload bytes only. Scalars and protocol metadata are excluded.
                            messagePayload = worker ? read + written : 0;
                        } finally { if (worker) await s.close(); else s.close(); }
                    }
                    samples.sort((a, b) => a - b);
                    const percentile = p => +samples[Math.ceil(p * samples.length) - 1].toFixed(4);
                    rows.push({n, mode, transport, p50ms: percentile(.5), p95ms: percentile(.95),
                        guestRead, guestWritten, workerPayloadBytes: messagePayload,
                        workerCallerCopyBytes: worker ? (mode === "snapshot-reopen" ? guestWritten :
                            mode.endsWith("-into") ? 64 : 0) : 0});
                }
            }
        }
        return rows;
    });
    console.log(JSON.stringify({chromium: browser.version(), sha256: createHash("sha256").update(image).digest("hex"),
        warmups: 3, samples: 15, results}, null, 2));
} finally {
    await browser?.close();
    server.close();
}
