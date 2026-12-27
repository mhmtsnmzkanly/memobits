// Compare two platform source trees with identical generated Wasm in Chromium.
const { chromium } = require("playwright");
const fs = require("node:fs");
const http = require("node:http");
const path = require("node:path");
const { fixture } = require("../../../crates/memobits-runner/web/platform/security.cjs");
const roots = process.argv.slice(2).map(root => path.resolve(root, "crates/memobits-runner/web/platform"));
if (!roots.length) throw Error("Pass one or more repository roots");

function guest(kind) {
    const binary = kind === "forward" || kind === "push-binary";
    // 85 packed words, each containing three ASCII asterisks.
    const repeated = Array(85).fill([65, 170, 212, 168, 1, 65, 3, 16, 4]).flat();
    const command = [
        ...[1, 0, 0, 0, 0, 0, 0, +binary].flatMap(n => [65, n]), 16, 1,
        ...(kind === "forward" ? [65, 0, 16, 2, 16, 3] :
            kind === "text" ? [65, 42, 65, 1, 16, 4] : kind.startsWith("push-") ? repeated : []),
        16, 5,
    ];
    // The startup turn emits nothing. All other turns have a deterministic batch.
    return fixture([16, 0, 4, 64, ...Array(kind === "forward" ? 1 : 128).fill(command).flat(), 11, 65, 42],
        [["wire_kind", 0, true], ["wire_begin", 8, false], ["wire_len", 0, true],
         ["wire_forward", 2, false], ["wire_push", 2, false], ["wire_finish", 0, false]]);
}

// Count nonempty JS byte array storage requests, excluding views. Only installed
// for accounting runs. No instrumented timings enter the sample series.
function counters() {
    const stats = globalThis.metrics = { bytes: 0, buffers: 0, sent: 0, transferred: 0 };
    const count = a => {
        if (a.byteLength) {
            stats.bytes += a.byteLength;
            stats.buffers++;
        }
        return a;
    };
    const original = Uint8Array, slice = original.prototype.slice;
    original.prototype.slice = function (...args) { return count(slice.apply(this, args)); };
    globalThis.Uint8Array = new Proxy(original, {
        construct(target, args) {
            const a = Reflect.construct(target, args);
            return typeof args[0] === "number" || ArrayBuffer.isView(args[0]) ? count(a) : a;
        },
    });
    const endpoint = typeof document === "undefined" ? self : Worker.prototype;
    const send = endpoint.postMessage;
    endpoint.postMessage = function (message, list) {
        if (message.type === "step" || message.type === "batch") {
            const views = message.type === "step" ? [message.event.bytes] : message.commands.map(c => c.bytes);
            for (const view of views) if (view) {
                stats.sent += view.byteLength;
                if (list?.includes(view.buffer)) stats.transferred += view.byteLength;
            }
            if (message.type === "batch") message.metrics = { ...stats };
        }
        const result = send.call(this, message, list);
        if (message.type === "ready" || message.type === "batch")
            for (const k in stats) stats[k] = 0;
        return result;
    };
}

const server = http.createServer((req, res) => {
    const [, side, mode, name] = req.url.split("/");
    if (!/^\d+$/.test(side) || !roots[side] || !/^\w[\w-]*\.mjs$/.test(name ?? ""))
        return res.writeHead(200, { "Content-Type": "text/html" }).end("<!doctype html><body>");
    const dir = roots[side];
    const file = [dir, path.dirname(dir)].map(d => path.join(d, name)).find(p => fs.existsSync(p));
    if (!file) return res.writeHead(404).end();
    let code = fs.readFileSync(file, "utf8");
    // Exercise the normal broker event path, substituting only the command sink.
    if (name === "broker.mjs") code = code.replace("const ctx = {", "globalThis.emitProbe = emit; const ctx = {")
        .replace(/return \{\s*command,/, "return { command(c) { globalThis.accept(c); },");
    if (mode === "count") {
        if (name === "worker.mjs") code = "(" + counters + ")();\n" + code;
        if (name === "session.mjs") code = code.replace("batch(data.commands, data.result)",
            "(globalThis.remote = data.metrics, batch(data.commands, data.result))");
    }
    res.writeHead(200, { "Content-Type": "text/javascript" }).end(code);
});

async function run(browser, index, count, worker, kind, size) {
    const page = await browser.newPage();
    try {
        await page.goto("http://127.0.0.1:" + server.address().port + "/" + index + "/" + (count ? "count" : "time") + "/");
        if (count) await page.evaluate(counters);
        const module = guest(kind);
        const result = await page.evaluate(async ({ module, size, worker, kind, count }) => {
            const { start } = await import("./session.mjs");
            const input = new Uint8Array(size).fill(173);
            let resolve, reject, calls = 0;
            const turns = [], { port1, port2 } = new MessageChannel();
            let started, queueBytes, queueBuffers;
            const done = new Promise((a, b) => { resolve = a; reject = b; });
            const timer = setTimeout(() => reject(Error("turn timeout")), 15000);
            const text = kind === "text" ? "*" : kind === "push-text" ? "*".repeat(255) : "";
            const width = kind === "push-binary" ? 255 : size;
            globalThis.accept = c => {
                calls++;
                if (c.bytes.byteLength !== width || c.bytes.buffer.byteLength !== width ||
                    (size && (c.bytes[0] !== 173 || c.bytes[size - 1] !== 173)) ||
                    (kind === "push-binary" && (c.bytes[0] !== 42 || c.bytes[254] !== 42)) ||
                    c.text !== text) throw Error("payload mismatch");
            };
            port1.onmessage = () => {
                if (count) for (const k in metrics) metrics[k] = 0;
                calls = 0;
                started = performance.now();
                emitProbe(1, 1, 0, "", size ? input : undefined);
                if (count) {
                    queueBytes = metrics.bytes;
                    queueBuffers = metrics.buffers;
                }
            };
            let app;
            try {
                app = await start(new Uint8Array(module.bytes), module.descriptor, document.body, {}, {
                    worker, onError: reject,
                    onResult(value) {
                        if (value !== 42) return reject(Error("bad return"));
                        if (started !== undefined) {
                            turns.push(performance.now() - started);
                            if (calls !== (size ? 1 : 128) || input.length !== size)
                                return reject(Error("count or caller ownership mismatch"));
                            if (turns.length === (count ? 1 : 35)) return resolve();
                        }
                        port2.postMessage(1);
                    },
                });
                await done;
                if (!count) return { ms: turns.slice(5) };
                const cmd = worker ? remote : metrics;
                const sent = metrics.sent + (worker ? remote.sent : 0);
                if (sent !== (worker ? size + width * calls : 0)) throw Error("unexpected message size");
                return { queueBytes, queueBuffers, commandBytes: cmd.bytes - (worker ? 0 : queueBytes),
                    commandBuffers: cmd.buffers - (worker ? 0 : queueBuffers), sent,
                    transferred: metrics.transferred + (worker ? remote.transferred : 0) };
            } finally {
                clearTimeout(timer);
                app?.close();
                port1.close();
                port2.close();
            }
        }, { module, size, worker, kind, count });
        return { side: index, worker, kind, size, sha256: module.descriptor.sha256, ...result };
    } finally { await page.close(); }
}

(async () => {
    await new Promise(resolve => server.listen(0, "127.0.0.1", resolve));
    let browser;
    try {
        browser = await chromium.launch();
        console.log(JSON.stringify({ chromium: browser.version() }));
        for (const [kind, size] of [["empty", 0], ["text", 0], ["push-text", 0],
            ["push-binary", 0], ["forward", 65536], ["forward", 1048576]])
            for (const worker of [false, true])
                for (const count of [true, false])
                    for (const index of count ? roots.keys() : [...roots.keys(), ...[...roots.keys()].reverse()])
                        console.log(JSON.stringify(await run(browser, index, count, worker, kind, size)));
    } finally { await browser?.close(); }
})().catch(e => { console.error(e); process.exitCode = 1; }).finally(() => server.close());
