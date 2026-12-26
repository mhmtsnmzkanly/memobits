const http = require("node:http");
module.exports = async ({ page, base, assert }) => {
    const size = process.env.MEMOBITS_LARGE_STREAM ? 100 * 1024 * 1024 : 2 * 1024 * 1024 + 17;
    const block = Buffer.alloc(65536, 42);
    const server = http.createServer((req, res) => {
        res.setHeader("Access-Control-Allow-Origin", "*");
        res.setHeader("Access-Control-Allow-Methods", "GET,POST,OPTIONS");
        res.setHeader("Access-Control-Allow-Headers", "content-type,x-memobits-chunk");
        if (req.method === "OPTIONS") return res.end();
        if (req.url === "/stall") {
            res.writeHead(200);
            res.flushHeaders();
            return;
        }
        if (req.url === "/fail") {
            res.writeHead(500);
            return res.end();
        }
        if (req.url === "/upload") {
            let n = 0;
            req.on("data", (v) => (n += v.length));
            req.on("end", () => {
                res.statusCode = n <= 65536 ? 200 : 413;
                res.end();
            });
            return;
        }
        let left = size;
        const pump = () => {
            while (left > 0 && !res.destroyed) {
                const n = Math.min(left, block.length);
                left -= n;
                if (!res.write(block.subarray(0, n))) {
                    res.once("drain", pump);
                    return;
                }
            }
            if (!res.destroyed) res.end();
        };
        pump();
    });
    await new Promise((r) => server.listen(0, "127.0.0.1", r));
    const origin = "http://127.0.0.1:" + server.address().port;
    try {
        const result = await page.evaluate(
            async ({ base, origin, size }) => {
                const { createBroker } = await import(new URL("./broker.mjs", base).href);
                const events = [];
                const broker = createBroker(
                    document.createElement("div"),
                    {
                        grants: ["network", "storage", "files", "downloads", "streams"],
                        origins: [origin],
                        endpoints: {
                            1: origin + "/stream",
                            2: origin + "/fail",
                            3: origin + "/upload",
                            4: origin + "/stall",
                        },
                        httpMethods: { 1: ["GET"], 2: ["GET"], 3: ["POST"], 4: ["GET"] },
                        storage: { namespace: "stream-test", keys: [1] },
                    },
                    (e) => events.push(e),
                );
                const check = (v, msg) => {
                    if (!v) throw Error(msg);
                };
                const cmd = (op, args, bytes) =>
                    broker.command({
                        op,
                        args: [...args, ...Array(6 - args.length).fill(0)],
                        text: "",
                        bytes,
                    });
                const done = async (id, status = 0) => {
                    const until = Date.now() + 30000;
                    while (Date.now() < until) {
                        const i = events.findIndex((e) => e.kind === 2 && e.id === id);
                        if (i >= 0) {
                            const e = events.splice(i, 1)[0];
                            check(e.status === status, "status " + id + " " + e.status);
                            return e;
                        }
                        await new Promise((r) => setTimeout(r, 0));
                    }
                    throw Error("timeout " + id);
                };
                const start = performance.now();
                let count = 0,
                    total = 0;
                try {
                    check(cmd(120, [10, 1, 30000]) === 0, "open");
                    await done(10);
                    while (true) {
                        check(cmd(121, [11, 10, 65536]) === 0, "pull");
                        const e = await done(11);
                        check(e.bytes.length <= 65536 && e.bytes.every((v) => v === 42), "chunk");
                        total += e.bytes.length;
                        count++;
                        if (e.x === 1) break;
                    }
                    check(total === size, "length " + total);
                    check(cmd(122, [10]) === 0, "close");
                    check(cmd(121, [12, 10, 1]) === -2, "closed");
                    check(cmd(120, [20, 2, 1000]) === 0, "failure open");
                    await done(20, 3);
                    check(cmd(120, [21, 99, 1000]) === -1, "deny endpoint");
                    check(cmd(120, [22, 4, 5000]) === 0, "stall open");
                    await done(22);
                    check(cmd(121, [23, 22, 100]) === 0, "pending pull");
                    check(cmd(121, [24, 22, 100]) === -2, "overlap");
                    check(cmd(122, [22]) === 0, "cancel");
                    await done(23, 3);
                    const denied = createBroker(document.createElement("div"), {
                        grants: ["network"],
                        endpoints: { 1: location.href },
                    });
                    check(
                        denied.command({ op: 120, args: [1, 1, 1000, 0, 0, 0] }) === -1,
                        "stream grant",
                    );
                    denied.close();
                    check(cmd(124, [30, 3, 0], new Uint8Array([1, 2])) === 0, "upload");
                    await done(30);
                    check(cmd(124, [31, 1, 0], new Uint8Array([1])) === -1, "deny upload");
                    check(cmd(125, [40, 1, 0], new Uint8Array([1, 2, 3])) === 0, "put");
                    await done(40);
                    check(cmd(126, [41, 1, 0]) === 0, "get");
                    check([...(await done(41)).bytes].join() === "1,2,3", "stored");
                    check(cmd(127, [42, 1, 0]) === 0, "remove");
                    await done(42);
                    cmd(126, [43, 1, 0]);
                    await done(43, 5);
                    check(cmd(125, [44, 9, 0], new Uint8Array([1])) === -1, "deny key");
                    // A save must be initiated with transient user activation.
                    Object.defineProperty(navigator, "userActivation", {
                        configurable: true,
                        value: { isActive: false },
                    });
                    try {
                        check(cmd(129, [50]) === -1, "deny inactive save");
                    } finally {
                        delete navigator.userActivation;
                    }
                    return { total, count, ms: Math.round(performance.now() - start) };
                } finally {
                    broker.close();
                }
            },
            { base, origin, size },
        );
        assert.equal(result.total, size);
        console.log("Streaming:", result);
        await page.evaluate(
            async ({ base }) => {
                const { createBroker } = await import(new URL("./broker.mjs", base).href);
                const root = document.createElement("div"),
                    button = document.createElement("button");
                button.textContent = "Save test file";
                root.append(button);
                document.body.append(root);
                const events = [];
                const broker = createBroker(root, { grants: ["downloads", "streams"] }, (e) =>
                    events.push(e),
                );
                const dir = await navigator.storage.getDirectory();
                const handle = await dir.getFileHandle("stream-test.bin", { create: true });
                const oldPicker = window.showSaveFilePicker;
                window.showSaveFilePicker = async () => handle;
                const cmd = (op, args, bytes) =>
                    broker.command({
                        op,
                        args: [...args, ...Array(6 - args.length).fill(0)],
                        bytes,
                    });
                const done = async (id) => {
                    for (let i = 0; i < 3000; i++) {
                        const at = events.findIndex((e) => e.kind === 2 && e.id === id);
                        if (at >= 0) {
                            const e = events.splice(at, 1)[0];
                            if (e.status !== 0) throw Error("save status " + e.status);
                            return;
                        }
                        await new Promise((r) => setTimeout(r, 10));
                    }
                    throw Error("save timeout");
                };
                button.onclick = () => {
                    if (cmd(129, [50]) !== 0) throw Error("save open");
                };
                window.saveTest = async () => {
                    try {
                        await done(50);
                        if (cmd(130, [51, 50], new Uint8Array([4, 5])) !== 0)
                            throw Error("save write");
                        await done(51);
                        if (cmd(131, [52, 50]) !== 0) throw Error("save finish");
                        await done(52);
                        const v = new Uint8Array(await (await handle.getFile()).arrayBuffer());
                        if (v.join() !== "4,5") throw Error("save bytes");
                    } finally {
                        window.showSaveFilePicker = oldPicker;
                        await dir.removeEntry("stream-test.bin");
                        broker.close();
                        root.remove();
                        delete window.saveTest;
                    }
                };
            },
            { base },
        );
        await page.getByRole("button", { name: "Save test file" }).click();
        await page.evaluate(() => window.saveTest());
        await page.evaluate(
            async ({ base }) => {
                const { createBroker } = await import(new URL("./broker.mjs", base).href);
                const root = document.createElement("div"),
                    button = document.createElement("button");
                button.textContent = "Pick test file";
                root.append(button);
                document.body.append(root);
                const events = [];
                const broker = createBroker(root, { grants: ["files", "streams"] }, (e) =>
                    events.push(e),
                );
                const cmd = (op, args) =>
                    broker.command({ op, args: [...args, ...Array(6 - args.length).fill(0)] });
                const done = async (id, status = 0) => {
                    for (let i = 0; i < 3000; i++) {
                        const at = events.findIndex((e) => e.kind === 2 && e.id === id);
                        if (at >= 0) {
                            const e = events.splice(at, 1)[0];
                            if (e.status !== status) throw Error("file status " + e.status);
                            return e;
                        }
                        await new Promise((r) => setTimeout(r, 10));
                    }
                    throw Error("file timeout");
                };
                button.onclick = () => cmd(128, [60]);
                window.fileTest = async () => {
                    try {
                        const e = await done(60);
                        if (e.y !== 1048593 || e.x !== 60) throw Error("file size");
                        if (cmd(105, [61, 60]) !== -4) throw Error("legacy size guard");
                        if (cmd(123, [62, 60, 1048589, 10]) !== 0) throw Error("range");
                        const tail = await done(62);
                        if (
                            tail.x !== 1 ||
                            tail.bytes.length !== 4 ||
                            tail.bytes.some((v) => v !== 42)
                        )
                            throw Error("file tail");
                        if (cmd(107, [60]) !== 0 || cmd(123, [63, 60, 0, 10]) !== -2)
                            throw Error("release");
                    } finally {
                        broker.close();
                        root.remove();
                        delete window.fileTest;
                    }
                };
            },
            { base },
        );
        const chooser = page.waitForEvent("filechooser");
        await page.getByRole("button", { name: "Pick test file" }).click();
        await (
            await chooser
        ).setFiles({
            name: "large.bin",
            mimeType: "application/octet-stream",
            buffer: Buffer.alloc(1048593, 42),
        });
        await page.evaluate(() => window.fileTest());
    } finally {
        server.closeAllConnections();
        await new Promise((r) => server.close(r));
    }
};

if (require.main === module) {
    const { chromium } = require("playwright");
    const fs = require("node:fs"),
        path = require("node:path");
    const assert = require("node:assert/strict");
    const arg = process.argv[2];
    if (!arg) throw Error("usage: node streams.cjs STREAM_EXAMPLE_DIST");
    const root = fs.realpathSync(arg);
    const server = http.createServer((req, res) => {
        const name = new URL(req.url, "http://localhost").pathname.slice(1) || "index.html";
        if (name === "test.html")
            return res
                .writeHead(200, { "Content-Type": "text/html" })
                .end("<!doctype html><body></body>");
        if (name === "stream-fixture.txt" && process.env.MEMOBITS_LARGE_STREAM) {
            const block = Buffer.alloc(65536, 42);
            let remaining = 100 * 1024 * 1024;
            const pump = () => {
                while (remaining > 0 && !res.destroyed) {
                    remaining -= block.length;
                    if (!res.write(block)) {
                        res.once("drain", pump);
                        return;
                    }
                }
                if (!res.destroyed) res.end();
            };
            res.setHeader("Content-Type", "text/plain");
            pump();
            return;
        }
        if (!/^[a-zA-Z0-9_.-]+$/.test(name)) return res.writeHead(404).end();
        try {
            const file = fs.realpathSync(path.join(root, name));
            if (path.dirname(file) !== root || !fs.statSync(file).isFile()) throw Error();
            const types = {
                ".mjs": "text/javascript",
                ".js": "text/javascript",
                ".html": "text/html",
                ".json": "application/json",
                ".wasm": "application/wasm",
                ".css": "text/css",
                ".txt": "text/plain",
            };
            res.writeHead(200, {
                "Content-Type": types[path.extname(file)] || "application/octet-stream",
            });
            fs.createReadStream(file).pipe(res);
        } catch {
            res.writeHead(404).end();
        }
    });
    (async () => {
        await new Promise((r) => server.listen(0, "127.0.0.1", r));
        const base = "http://127.0.0.1:" + server.address().port + "/";
        let browser;
        try {
            browser = await chromium.launch();
            const page = await browser.newPage();
            await page.goto(base + "test.html");
            await module.exports({ page, base, assert });
            await page.addInitScript(() => {
                window.streamMetrics = { count: 0, bytes: 0, max: 0 };
                const post = Worker.prototype.postMessage;
                Worker.prototype.postMessage = function (message, ...rest) {
                    if (
                        message?.type === "step" &&
                        message.event?.kind === 2 &&
                        message.event.id === 11
                    ) {
                        const n = message.event.bytes?.length || 0;
                        window.streamMetrics.count++;
                        window.streamMetrics.bytes += n;
                        window.streamMetrics.max = Math.max(window.streamMetrics.max, n);
                    }
                    return post.call(this, message, ...rest);
                };
            });
            await page.goto(base);
            const start = Date.now();
            await page.waitForFunction(
                () => document.body.textContent.includes("Stream complete"),
                null,
                { timeout: 120000 },
            );
            const metrics = await page.evaluate(() => window.streamMetrics);
            assert.equal(metrics.bytes, process.env.MEMOBITS_LARGE_STREAM ? 100 * 1024 * 1024 : 32);
            assert.ok(metrics.max <= 65536);
            console.log("Guest stream completed in", Date.now() - start, "ms", metrics);
        } finally {
            await browser?.close();
            server.closeAllConnections();
            server.close();
        }
    })().catch((e) => {
        console.error(e);
        process.exitCode = 1;
    });
}
