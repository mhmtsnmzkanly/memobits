// Exercise the real session, transport and Worker with an injectable event source.
// Only the regression server's /transfer/ path serves these test modules.
const { fixture } = require("./security.cjs");

exports.instrument = (name, data) => {
    if (name === "transport.mjs") return data.toString().replace(
        "export async function createTransport(", "async function realTransport(",
    ) + `
        export async function createTransport(...args) {
            const transport = await realTransport(...args);
            return {
                ...transport,
                close() {
                    transport.close();
                    globalThis.transportCloses++;
                },
            };
        }`;
    if (name === "ui.mjs") return `
        export function install({ root, emit, add, release }) {
            root.attach = () => add(1, 0, "button", document.createElement("button"));
            root.detach = () => release(1);
            root.enqueue = bytes => emit(1, 1, 0, "", bytes);
            return {
                command: (op, args, text, bytes) => root.received.push(bytes),
                close() { root.closed++; },
            };
        }`;
    if (name === "worker.mjs") return `
        const send = self.postMessage.bind(self);
        self.postMessage = (message, transfers) => {
            const buffers = message.commands?.map(c => c.bytes.buffer);
            send(message, transfers);
            if (buffers?.length)
                send({ type: "trace", lengths: buffers.map(b => b.byteLength) });
        };
    ` + data;
    return data;
};

// On binary input, emit two independent copies and grow Wasm memory.
// Returning the previous page count checks that memory survives each transfer.
const forward = [
    ...[1, 0, 0, 0, 0, 0, 0, 1].flatMap(n => [65, n]), 16, 1,
    65, 0, 16, 2, 16, 3, 16, 4,
];
const guest = fixture([
    16, 0, 4, 127, ...forward, ...forward, 65, 1, 64, 0, 5, 65, 0, 11,
], [
    ["wire_mode", 0, true], ["wire_begin", 8, false], ["wire_len", 0, true],
    ["wire_forward", 2, false], ["wire_finish", 0, false],
], [1, 1, 1, 8]);

exports.run = async (browser, base, assert) => {
    const page = await browser.newPage();
    try {
        await page.goto(new URL("./transfer/", base).href);
        const results = await page.evaluate(async ({ bytes, descriptor }) => {
            const { start } = await import("./session.mjs");
            const traces = [], steps = [];
            let rejectPost = false, sparse = false;
            window.Worker = class extends Worker {
                constructor(...args) {
                    super(...args);
                    this.addEventListener("message", e => {
                        if (sparse && e.data.type === "batch") {
                            const args = [1, 0, 0, 0, 0, 0];
                            const command = {op:1, args, text:"", bytes:new Uint8Array()};
                            e.data.commands = [command, structuredClone(command)];
                            delete e.data.commands[1].args[2];
                        }
                        if (e.data.type !== "trace") return;
                        e.stopImmediatePropagation();
                        traces.push(e.data.lengths);
                    });
                }
                postMessage(message, transfers) {
                    const buffer = message.event?.bytes?.buffer;
                    if (buffer && rejectPost) throw Error("post failed");
                    const size = buffer?.byteLength;
                    super.postMessage(message, transfers);
                    if (buffer) steps.push([size, buffer.byteLength]);
                }
            };
            class Aliasing extends Uint8Array {
                slice() { return this; }
            }
            const module = Uint8Array.from(bytes);
            const wait = async predicate => {
                for (let i = 0; i < 400; i++) {
                    if (predicate()) return;
                    await new Promise(resolve => setTimeout(resolve, 10));
                }
                throw Error("transfer timeout");
            };
            // Interrupt startup while the direct transport is still being created.
            globalThis.transportCloses = 0;
            const startup = new AbortController();
            const startupErrors = [];
            const startupRoot = Object.assign(document.createElement("main"), { closed: 0 });
            const pending = start(module, descriptor, startupRoot, {}, {
                worker: false, signal: startup.signal,
                onError: e => startupErrors.push(e.message),
            });
            startup.abort();
            const rejection = await pending.then(() => "resolved", e => e.message);
            const cancellation = {
                rejection, startupErrors, brokerCloses: startupRoot.closed,
                transportCloses: globalThis.transportCloses,
            };
            const runs = [];
            for (const worker of [false, true]) {
                for (const action of ["roundtrip", "close", "abort", "overflow", ...(worker ? ["error"] : [])]) {
                    const root = Object.assign(document.createElement("main"), { received: [], closed: 0 });
                    const controller = new AbortController();
                    const turns = [], errors = [];
                    const app = await start(module, descriptor, root, { limits: { queueBytes: 9 } }, {
                        worker, signal: controller.signal,
                        onResult: n => turns.push(n),
                        onError: e => errors.push(e.message),
                    });
                    try {
                        await wait(() => turns.length);
                        const memory = new WebAssembly.Memory({ initial: 1 });
                        const sources = [
                            new Aliasing(new ArrayBuffer(8), 2, 3),
                            new Uint8Array(new SharedArrayBuffer(8), 2, 3),
                            new Uint8Array(memory.buffer, 2, 3),
                        ];
                        const enqueue = root.enqueue;
                        rejectPost = action === "error";
                        // Reuse handle 1 while its old events are queued. Each
                        // snapshot must arrive on its own turn in enqueue order.
                        for (const [index, source] of sources.entries()) {
                            root.attach();
                            source.set([11 + index, 22, 33]);
                            enqueue(source);
                            source.fill(99);
                            root.detach();
                        }
                        if (action === "close") app.close();
                        if (action === "abort") controller.abort();
                        if (action === "overflow") enqueue(Uint8Array.of(1));
                        if (action === "roundtrip") {
                            enqueue(new Uint8Array());
                            await wait(() => turns.length === 5 && (!worker || traces.length === 4));
                        } else await wait(() => app.stats().closed);
                        app.close();
                        enqueue(new Uint8Array());
                        if (sources.some(s => s.length !== 3 || s[0] !== 99) || module.length !== bytes.length)
                            throw Error("caller storage lost");
                        runs.push({ action, turns, errors, closed: root.closed, queued: app.stats().queued,
                            received: root.received.map(b => [b.buffer.byteLength, ...b]) });
                    } finally {
                        app.close();
                    }
                }
            }
            // A malformed second command must prevent dispatch of the first.
            sparse = true;
            rejectPost = false;
            const root = Object.assign(document.createElement("main"), {received:[], closed:0});
            const errors = [];
            const app = await start(module, descriptor, root, {}, {
                worker:true, onError:e => errors.push(e.message),
            });
            await wait(() => app.stats().closed || app.stats().turns);
            app.close();
            return { runs, traces, steps, cancellation, errors, dispatched:root.received.length };
        }, guest);
        assert.deepEqual(results.errors, ["invalid command"]);
        assert.equal(results.dispatched, 0);
        assert.deepEqual(results.cancellation, {
            rejection: "session closed", startupErrors: ["execution cancelled"],
            brokerCloses: 1, transportCloses: 1,
        });
        for (const { action, turns, errors, closed, queued, received } of results.runs) {
            const ok = action === "roundtrip";
            assert.equal(closed, 1);
            assert.equal(queued, 0);
            assert.deepEqual(turns, ok ? [0, 1, 2, 3, 4] : [0]);
            assert.deepEqual(errors, {
                roundtrip: [], close: [], abort: ["execution cancelled"],
                overflow: ["event byte queue full"], error: ["post failed"],
            }[action]);
            const echoed = [11, 12, 13].flatMap(n => [[3, n, 22, 33], [3, n, 22, 33]]);
            assert.deepEqual(received, ok ? [...echoed, [0], [0]] : []);
        }
        assert.deepEqual(results.steps, [[3, 0], [3, 0], [3, 0], [0, 0]]);
        assert.deepEqual(results.traces, Array(4).fill([0, 0]));
    } finally {
        await page.close();
    }
};
