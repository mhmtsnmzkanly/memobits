const transfer = require("./transfer.cjs");
const { fixture } = require("./security.cjs");
const { chromium } = require("playwright");
const http = require("node:http");
const fs = require("node:fs");
const path = require("node:path");
const assert = require("node:assert/strict");
const constant = (n) => [65, ...(n > 63 ? [n & 127 | 128, n >> 7] : [n])];
const send = (
    id,
) => [...[321, id, 0, 0, 0, 0, 0, 0].flatMap(constant), 16, 0, 16, 1];
const guest = fixture([...send(1), ...send(2), ...constant(42)], [
    ["wire_begin", 8, false],
    ["wire_finish", 0, false],
]);
// A packaged boot request asks the host for credentials once.
const bootGuest = fixture([
    16,
    0,
    69,
    4,
    64,
    ...[600, 1, 1, 0, 0, 0, 0, 0].flatMap(constant),
    16,
    1,
    16,
    2,
    11,
    ...constant(42),
], [["wire_kind", 0, true], ["wire_begin", 8, false], [
    "wire_finish",
    0,
    false,
]]);
(async () => {
    const server = http.createServer((req, res) => {
        let name = new URL(req.url, "http://localhost").pathname.slice(1);
        const testing = name.startsWith("transfer/");
        if (testing) {
            name = name.slice("transfer/".length);
            res.setHeader("Cross-Origin-Opener-Policy", "same-origin");
            res.setHeader("Cross-Origin-Embedder-Policy", "require-corp");
        }
        if (!name || name === "test.html") {
            return res.writeHead(200, { "content-type": "text/html" }).end(
                "<!doctype html><main></main>",
            );
        }
        if (!/^[a-zA-Z0-9_.-]+$/.test(name)) return res.writeHead(404).end();
        try {
            const local = path.join(__dirname, name);
            const data = fs.readFileSync(
                fs.existsSync(local) ? local : path.join(__dirname, "..", name),
            );
            res.writeHead(200, { "content-type": "text/javascript" }).end(testing ? transfer.instrument(name, data) : data);
        } catch {
            res.writeHead(404).end();
        }
    });
    await new Promise((r) => server.listen(0, "127.0.0.1", r));
    let browser;
    let failures = 0;
    try {
        browser = await chromium.launch({
            args: [
                "--enable-unsafe-swiftshader",
                "--enable-unsafe-webgpu",
                "--use-angle=swiftshader",
            ],
        });
        const page = await browser.newPage();
        await page.goto("http://127.0.0.1:" + server.address().port);
        const check = async (name, fn, arg) => {
            try {
                await fn(arg);
                console.log(name + " passed");
            } catch (e) {
                failures++;
                console.error(name + " FAILED", e.message);
            }
        };
        await check("Worker transfers", () => transfer.run(browser, page.url(), assert));
        await check("B1 terminal ordering", async (f) => {
            const results = await page.evaluate(async (f) => {
                const { start } = await import("./session.mjs");
                const calls = [];
                for (const worker of [false, true]) {
                    const app = await start(
                        Uint8Array.from(f.bytes),
                        f.descriptor,
                        document.querySelector("main"),
                        { grants: ["state"], limits: { queueEvents: 1 } },
                        {
                            worker,
                            onError: (e) => calls.push("error:" + e.message),
                            onResult: () => calls.push("result"),
                        },
                    );
                    for (let i = 0; i < 200 && !app.stats().closed; i++) {
                        await new Promise((r) => setTimeout(r, 5));
                    }
                    app.close();
                }
                return calls;
            }, f);
            assert.deepEqual(results, [
                "error:event queue full",
                "error:event queue full",
            ]);
        }, guest);
        await check("B2 failed capture cleanup", async () => {
            const result = await page.evaluate(async () => {
                const { createBroker } = await import("./broker.mjs");
                const stream = document.createElement("canvas").captureStream();
                const track = stream.getTracks()[0];
                const old = navigator.mediaDevices.getUserMedia;
                const play = HTMLMediaElement.prototype.play;
                let preview;
                navigator.mediaDevices.getUserMedia = async () => stream;
                HTMLMediaElement.prototype.play = function () {
                    preview = this;
                    return Promise.reject(Error("play"));
                };
                const events = [];
                const broker = createBroker(document.querySelector("main"), {
                    grants: ["camera", "recording"],
                }, (e) => events.push(e));
                try {
                    broker.command({ op: 234, args: [1, 0, 0, 0, 0, 0] });
                    for (let i = 0; i < 200 && !events.length; i++) {
                        await new Promise((r) => setTimeout(r, 5));
                    }
                    const recording = broker.command({
                        op: 235,
                        args: [1, 0, 0, 0, 0, 0],
                    });
                    return {
                        ended: track.readyState,
                        detached: preview?.srcObject === null,
                        recording,
                        failed: events[0]?.kind,
                    };
                } finally {
                    broker.close();
                    navigator.mediaDevices.getUserMedia = old;
                    HTMLMediaElement.prototype.play = play;
                    track.stop();
                }
            });
            assert.deepEqual(result, {
                ended: "ended",
                detached: true,
                recording: -2,
                failed: 41,
            });
        });
        await check("B2 pending capture cannot be consumed", async () => {
            const result = await page.evaluate(async () => {
                const { createBroker } = await import("./broker.mjs");
                const video = document.createElement("canvas").captureStream();
                const audio = new AudioContext();
                const destination = audio.createMediaStreamDestination();
                const stream = new MediaStream([
                    ...video.getTracks(),
                    ...destination.stream.getTracks(),
                ]);
                const oldGet = navigator.mediaDevices.getUserMedia;
                const oldPlay = HTMLMediaElement.prototype.play;
                let rejectPlay, playing = false;
                navigator.mediaDevices.getUserMedia = async () => stream;
                HTMLMediaElement.prototype.play = function () {
                    playing = true;
                    return new Promise((_, reject) => rejectPlay = reject);
                };
                const events = [];
                const broker = createBroker(document.querySelector("main"), {
                    grants: ["camera", "microphone", "recording", "recording.stream"],
                }, (e) => events.push(e));
                try {
                    const send = (op) => broker.command({ op, args: [1, 0, 0, 0, 0, 0] });
                    broker.command({ op: 234, args: [1, 0, 2, 0, 0, 0] });
                    for (let i = 0; i < 200 && !playing; i++) {
                        await new Promise((r) => setTimeout(r, 5));
                    }
                    if (!playing) throw Error("preview did not start");
                    const commands = [send(238), send(235), send(244)];
                    rejectPlay(Error("playback failed"));
                    for (let i = 0; i < 200 && !events.some((e) => e.kind === 41); i++) {
                        await new Promise((r) => setTimeout(r, 5));
                    }
                    return {
                        commands,
                        ended: stream.getTracks().every((t) => t.readyState === "ended"),
                    };
                } finally {
                    broker.close();
                    navigator.mediaDevices.getUserMedia = oldGet;
                    HTMLMediaElement.prototype.play = oldPlay;
                    stream.getTracks().forEach((t) => t.stop());
                    await audio.close();
                }
            });
            assert.deepEqual(result, { commands: [-2, -2, -2], ended: true });
        });
        await check("B3 readback submission budget", async () => {
            const result = await page.evaluate(async () => {
                const { createBroker } = await import("./broker.mjs");
                const events = [];
                const broker = createBroker(document.querySelector("main"), {
                    grants: ["gpu.webgpu"],
                }, (e) => events.push(e));
                const send = (op, args, bytes) =>
                    broker.command({
                        op,
                        args: [...args, ...Array(6 - args.length).fill(0)],
                        bytes,
                    });
                try {
                    if (send(500, [1, 0, 8, 8, 1])) throw Error("surface");
                    for (
                        let i = 0;
                        i < 1000 && !events.some((e) => e.kind === 40 || e.kind === 41);
                        i++
                    ) {
                        await new Promise((r) => setTimeout(r, 5));
                    }
                    if (events.some((e) => e.kind === 41)) return "unavailable";
                    if (send(501, [2, 1, 0, 4])) throw Error("buffer");
                    const writes = Array.from(
                        { length: 4 },
                        () => send(502, [2, 0], new Uint8Array([1, 2, 3, 4])),
                    );
                    return { writes, read: send(509, [2, 0, 4]) };
                } finally {
                    broker.close();
                }
            });
            if (result === "unavailable") console.log("WebGPU submission budget unavailable");
            else assert.deepEqual(result, { writes: [0, 0, 0, 0], read: -4 });
        });
        await check("B3 ordered GPU readback", async () => {
            const result = await page.evaluate(async () => {
                const { createBroker } = await import("./broker.mjs");
                const output = [];
                for (const backend of [0, 1]) {
                    const events = [];
                    const broker = createBroker(document.querySelector("main"), {
                        grants: ["gpu.webgl", "gpu.webgpu"],
                    }, (e) => events.push(e));
                    const send = (op, args, bytes) =>
                        broker.command({
                            op,
                            args: [...args, ...Array(6 - args.length).fill(0)],
                            bytes,
                        });
                    try {
                        if (send(500, [1, 0, 8, 8, backend]) !== 0) throw Error("surface");
                        if (backend) {
                            for (
                                let i = 0;
                                i < 1000 && !events.some((e) => e.kind === 40 || e.kind === 41);
                                i++
                            ) await new Promise((r) => setTimeout(r, 5));
                            if (events.some((e) => e.kind === 41)) {
                                output.push("unavailable");
                                continue;
                            }
                        }
                        if (send(501, [2, 1, 0, 4]) !== 0) throw Error("buffer");
                        const first = send(502, [2, 0], new Uint8Array([1, 2, 3, 4]));
                        const read = send(509, [2, 0, 4]);
                        const synchronous = events.some((e) => e.kind === 60);
                        const second = send(502, [2, 0], new Uint8Array([5, 6, 7, 8]));
                        if (first || read || second || synchronous) {
                            throw Error("GPU command ordering");
                        }
                        for (
                            let i = 0;
                            i < 1000 && !events.some((e) => e.kind === 60 || e.kind === 41);
                            i++
                        ) await new Promise((r) => setTimeout(r, 5));
                        output.push([...events.find((e) => e.kind === 60)?.bytes ?? []]);
                    } finally {
                        broker.close();
                    }
                }
                return output;
            });
            console.log(
                "GPU backends exercised:",
                result.map((v, i) =>
                    ["WebGL", "WebGPU"][i] + (v === "unavailable" ? " unavailable" : "")
                ),
            );
            for (const item of result) {
                if (item !== "unavailable") assert.deepEqual(item, [1, 2, 3, 4]);
            }
            assert.notEqual(result[0], "unavailable");
        });
        await check("B4 unsuccessful response cancellation", async () => {
            const result = await page.evaluate(async () => {
                const { createBroker } = await import("./broker.mjs");
                const old = window.fetch;
                const cancelled = [];
                window.fetch = async () =>
                    new Response(
                        new ReadableStream({
                            cancel() {
                                cancelled.push(1);
                            },
                        }),
                        { status: 500 },
                    );
                const events = [];
                const broker = createBroker(document.querySelector("main"), {
                    grants: ["network", "streams", "advanced.network"],
                    origins: [location.origin],
                    endpoints: { 1: location.origin + "/test" },
                    httpMethods: { 1: ["POST"] },
                    advanced: {
                        routes: {
                            1: { url: location.origin + "/test", method: "GET", items: [0] },
                        },
                    },
                }, (e) => events.push(e));
                try {
                    const send = (op, args, bytes) =>
                        broker.command({
                            op,
                            args: [...args, ...Array(6 - args.length).fill(0)],
                            bytes,
                        });
                    const a = send(124, [1, 1, 0], new Uint8Array([1]));
                    const b = send(600, [2, 1, 0]);
                    for (let i = 0; i < 200 && events.length < 2; i++) {
                        await new Promise((r) => setTimeout(r, 5));
                    }
                    return {
                        a,
                        cancelled: cancelled.length,
                        status: events.map((e) => e.status),
                    };
                } finally {
                    broker.close();
                    window.fetch = old;
                }
            });
            assert.deepEqual(result, { a: 0, cancelled: 2, status: [3, 3] });
        });
        await check("B4 packaged callback cancellation", async () => {
            const bootPage = await browser.newPage();
            try {
                await bootPage.goto("http://127.0.0.1:" + server.address().port);
                const cancelled = await bootPage.evaluate(async (f) => {
                    document.body.innerHTML = '<main id="app"></main><p id="startup"></p>';
                    const nativeFetch = window.fetch;
                    let cancelled = 0;
                    window.fetch = async (input, options) => {
                        const url = new URL(input, location.href);
                        if (url.pathname.endsWith("/app.wasm")) {
                            return new Response(Uint8Array.from(f.bytes));
                        }
                        if (url.pathname.endsWith("/app.web.json")) {
                            return Response.json(f.descriptor);
                        }
                        if (url.pathname.endsWith("/policy.json")) {
                            return Response.json({
                                grants: ["advanced.network"],
                                hostRoutes: { credentials: { 1: "/auth" } },
                                advanced: {
                                    routes: {
                                        1: {
                                            url: location.origin + "/test",
                                            method: "GET",
                                            items: [0],
                                            auth: true,
                                        },
                                    },
                                },
                            });
                        }
                        if (url.pathname === "/auth") {
                            return new Response(
                                new ReadableStream({
                                    cancel() {
                                        cancelled++;
                                    },
                                }),
                                { status: 500 },
                            );
                        }
                        return nativeFetch(input, options);
                    };
                    await import("./boot.mjs");
                    for (let i = 0; i < 300 && !cancelled; i++) {
                        await new Promise((r) => setTimeout(r, 5));
                    }
                    window.dispatchEvent(new PageTransitionEvent("pagehide"));
                    return cancelled;
                }, bootGuest);
                assert.equal(cancelled, 1);
            } finally {
                await bootPage.close();
            }
        });
        await check("B4 image response cancellation", async () => {
            const result = await page.evaluate(async () => {
                const { createBroker } = await import("./broker.mjs");
                const original = window.fetch;
                let cancelled = 0;
                window.fetch = async () =>
                    new Response(
                        new ReadableStream({
                            cancel() {
                                cancelled++;
                            },
                        }),
                        { status: 500 },
                    );
                const events = [];
                const broker = createBroker(document.querySelector("main"), {
                    grants: ["canvas", "canvas.image"],
                    images: { picture: "/picture" },
                }, (e) => events.push(e));
                try {
                    const canvas = broker.command({ op: 200, args: [1, 0, 8, 8, 0, 0] });
                    const image = broker.command({
                        op: 206,
                        args: [1, 0, 0, 0, 0, 0],
                        text: "picture",
                    });
                    for (let i = 0; i < 200 && !events.some((e) => e.kind === 41); i++) {
                        await new Promise((r) => setTimeout(r, 5));
                    }
                    return { canvas, image, cancelled, failed: events.some((e) => e.kind === 41) };
                } finally {
                    broker.close();
                    window.fetch = original;
                }
            });
            assert.deepEqual(result, { canvas: 0, image: 0, cancelled: 1, failed: true });
        });
        await check("B4 packaged asset cancellation", async () => {
            const bootPage = await browser.newPage();
            try {
                await bootPage.goto("http://127.0.0.1:" + server.address().port);
                const result = await bootPage.evaluate(async () => {
                    document.body.innerHTML = '<main id="app"></main><p id="startup"></p>';
                    let cancelled = 0;
                    window.fetch = async () =>
                        new Response(
                            new ReadableStream({
                                cancel() {
                                    cancelled++;
                                },
                            }),
                            { status: 500 },
                        );
                    await import("./boot.mjs");
                    return { cancelled, status: document.querySelector("#startup").textContent };
                });
                assert.equal(result.cancelled, 3);
                assert.match(result.status, /Unable to load (app.wasm|app.web.json|policy.json)/);
            } finally {
                await bootPage.close();
            }
        });
        await check("B5 exact OPFS text", async () => {
            const result = await page.evaluate(async () => {
                const { createBroker } = await import("./broker.mjs");
                const events = [];
                const broker = createBroker(document.querySelector("main"), {
                    grants: ["advanced.files"],
                    advanced: { namespace: "regression", files: { 1: "value" } },
                }, (e) => events.push(e));
                const send = (op, id, text = "") =>
                    broker.command({ op, args: [id, 1, 0, 0, 0, 0], text });
                async function wait(id) {
                    for (let i = 0; i < 300; i++) {
                        const e = events.find((e) => e.id === id);
                        if (e) {
                            if (e.status) throw Error("status " + e.status);
                            return e.text;
                        }
                        await new Promise((r) => setTimeout(r, 5));
                    }
                    throw Error("timeout");
                }
                const values = ["\ufeff", "\ufeffa", "a\ufeffb"];
                const result = [];
                try {
                    let id = 1;
                    for (const v of values) {
                        send(611, id, v);
                        await wait(id++);
                        send(610, id);
                        result.push(await wait(id++));
                    }
                    send(612, id);
                    await wait(id);
                    return result;
                } finally {
                    broker.close();
                }
            });
            assert.deepEqual(result, ["\ufeff", "\ufeffa", "a\ufeffb"]);
        });
    } finally {
        await browser?.close();
        server.close();
    }
    if (failures) process.exitCode = 1;
})().catch((e) => {
    console.error(e);
    process.exitCode = 1;
});
