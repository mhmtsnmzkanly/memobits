// Chromium acceptance helpers. The harness serves the platform at base/.
const crypto = require("node:crypto");
function u(n) {
    const out = [];
    do {
        let b = n & 127;
        n >>>= 7;
        out.push(b | (n ? 128 : 0));
    } while (n);
    return out;
}
function str(s) {
    const b = [...Buffer.from(s)];
    return [...u(b.length), ...b];
}
function section(id, b) {
    return [id, ...u(b.length), ...b];
}
function fixture(body, imports = [], memory = []) {
    const types = [[[], [127]], ...imports.map(([, n, r]) => [Array(n).fill(127), r ? [127] : []])];
    const type = [
        ...u(types.length),
        ...types.flatMap(([p, r]) => [96, ...u(p.length), ...p, ...u(r.length), ...r]),
    ];
    const imp = [
        ...u(imports.length),
        ...imports.flatMap(([name], i) => [...str("memobits:custom"), ...str(name), 0, ...u(i + 1)]),
    ];
    const code = [0, ...body, 11];
    const bytes = Buffer.from([
        0,
        97,
        115,
        109,
        1,
        0,
        0,
        0,
        ...section(1, type),
        ...section(2, imp),
        ...section(3, [1, 0]),
        ...(memory.length ? section(5, memory) : []),
        ...section(7, [1, ...str("main"), 0, ...u(imports.length)]),
        ...section(10, [1, ...u(code.length), ...code]),
    ]);
    return {
        bytes: [...bytes],
        descriptor: {
            required: ["custom"],
            optional: [],
            sha256: crypto.createHash("sha256").update(bytes).digest("hex"),
        },
    };
}
module.exports = async ({ page, base, assert }) => {
    const spin = fixture([3, 64, 12, 0, 11, 65, 0]);
    const trap = fixture([0, 65, 0]);
    const invalid = fixture([65, 0], [["not_allowed", 0, true]]);
    const signature = fixture([65, 0], [["wire_kind", 1, true]]);
    const unbounded = fixture([65, 0], [], [1, 0, 1]);
    const huge = fixture([65, 0], [], [1, 1, 1, ...u(257)]);
    const begin = Array(8).fill([65, 0]).flat().concat([16, 0]);
    const push = [65, 0, 65, 3, 16, 1];
    // The final call crosses the turn limit and must trap before dispatch.
    const quota = fixture(
        [...begin, ...Array(349526).fill(push).flat(), 65, 0],
        [
            ["wire_begin", 8, false],
            ["wire_push", 2, false],
        ],
    );
    const readFixture = (name, count) =>
        fixture([...Array(count).fill([65, 0, 16, 0, 26]).flat(), 65, 42], [[name, 1, true]]);
    const byteRead = readFixture("wire_byte", 30000);
    const wordRead = readFixture("wire_word", 10000);
    // A turn is rejected before any command is dispatched.
    const malformed = fixture(
        [...begin, 65, 255, 1, 65, 1, 16, 1, 16, 2, 65, 0],
        [
            ["wire_begin", 8, false],
            ["wire_push", 2, false],
            ["wire_finish", 0, false],
        ],
    );
    const forwarding = fixture([...begin, 65, 1, 65, 2, 16, 1, 16, 2, 65, 0], [
        ["wire_begin", 8, false], ["wire_forward", 2, false], ["wire_finish", 0, false],
    ]);
    const badForward = fixture([...begin, 65, 127, 65, 1, 16, 1, 65, 0], [
        ["wire_begin", 8, false], ["wire_forward", 2, false],
    ]);
    const incomplete = fixture([...begin, 65, 0], [["wire_begin", 8, false]]);
    const commandQuota = fixture(
        [
            ...Array(129)
                .fill([...begin, 16, 1])
                .flat(),
            65,
            0,
        ],
        [
            ["wire_begin", 8, false],
            ["wire_finish", 0, false],
        ],
    );
    const result = await page.evaluate(
        async ({ spin, trap, invalid, signature, unbounded, huge, quota, byteRead, wordRead }) => {
            const { start } = await import("./session.mjs");
            const { createTransport, inspectV2 } = await import("./transport.mjs");
            const rejected = [];
            for (const f of [invalid, signature, unbounded, huge]) {
                try {
                    inspectV2(Uint8Array.from(f.bytes), f.descriptor);
                    rejected.push(false);
                } catch {
                    rejected.push(true);
                }
            }
            let wrong = false;
            try {
                await createTransport(Uint8Array.from(trap.bytes), {
                    ...trap.descriptor,
                    sha256: "0".repeat(64),
                });
            } catch {
                wrong = true;
            }
            const errors = [];
            for (const f of [spin, trap, quota]) {
                await new Promise(async (resolve, reject) => {
                    try {
                        const app = await start(
                            Uint8Array.from(f.bytes),
                            f.descriptor,
                            document.createElement("div"),
                            {},
                            {
                                timeoutMs: 1500,
                                onError: (e) => {
                                    errors.push(e.message);
                                    resolve();
                                },
                            },
                        );
                        setTimeout(() => {
                            app.close();
                            reject(Error("expected failure"));
                        }, 5000);
                    } catch (e) {
                        reject(e);
                    }
                });
            }
            const abort = new AbortController();
            const app = await start(
                Uint8Array.from(spin.bytes),
                spin.descriptor,
                document.createElement("div"),
                {},
                { signal: abort.signal, onError: (e) => errors.push(e.message) },
            );
            abort.abort();
            const aborted = app.stats().closed;
            const timings = [];
            for (const f of [byteRead, wordRead]) {
                const t = await createTransport(Uint8Array.from(f.bytes), f.descriptor);
                const event = { kind: 0, id: 0, status: 0, bytes: new Uint8Array([1, 2, 3]) };
                t.step(event);
                const t0 = performance.now();
                for (let i = 0; i < 5; i++) t.step(event);
                timings.push(performance.now() - t0);
                t.close();
            }
            return { rejected, wrong, errors, aborted, timings };
        },
        { spin, trap, invalid, signature, unbounded, huge, quota, byteRead, wordRead },
    );
    assert.deepEqual(result.rejected, [true, true, true, true]);
    assert.equal(result.wrong, true);
    assert.match(result.errors[0], /timed out/);
    assert.equal(result.errors.length, 4);
    assert.match(result.errors[1], /unreachable/);
    assert.match(result.errors[2], /turn byte budget exceeded/);
    assert.equal(result.aborted, true);
    assert.match(result.errors[3], /cancelled/);
    assert.ok(result.timings.every(Number.isFinite));
    const limits = await page.evaluate(async (f) => {
        const { start } = await import("./session.mjs");
        const { createBroker } = await import("./broker.mjs");
        const bytes = Uint8Array.from(f.bytes);
        const root = document.createElement("div");
        let rejected = 0;
        for (const limits of [{moduleBytes:bytes.length-1}, {queueBytes:0}, {memoryPages:1025},
                              {queueEvents:513}, {turnBytes:4194305}, {moduleBytes:16777217}]) {
            try {
                const session = await start(bytes, f.descriptor, root, {limits:{memoryPages:257,...limits}});
                session.close();
            } catch { rejected++; }
        }
        for (const worker of [true, false]) {
            const app = await start(bytes, f.descriptor, root, {
                limits:{memoryPages:257, moduleBytes:bytes.length, queueBytes:1, queueEvents:1}
            }, {worker});
            app.close();
        }
        const broker = createBroker(root, {grants:["ui"], limits:{handles:1025}});
        for (let id=1; id<=1025; id++)
            if (broker.command({op:1,args:[id,0,0,0,0,0]}) !== 0) throw Error("premature handle denial");
        const denied = broker.command({op:1,args:[1026,0,0,0,0,0]});
        broker.close();
        return [rejected,denied,root.childElementCount];
    },huge);
    assert.deepEqual(limits,[6,-4,0]);
    const forwarded = await page.evaluate(async ({forwarding,badForward}) => {
        const {createTransport} = await import("./transport.mjs");
        const event = {kind:2,id:1,status:0,text:"abcd"};
        const open = (f,limits) => createTransport(Uint8Array.from(f.bytes),f.descriptor,limits);
        const t = await open(forwarding);
        const text = t.step(event).commands[0].text;
        t.close();
        let range=false, quota=false, mode=false;
        const bad = await open(badForward);
        try { bad.step(event); } catch { range=true; } finally { bad.close(); }
        const limited = await open(forwarding,{turnBytes:1});
        try { limited.step(event); } catch { quota=true; } finally { limited.close(); }
        const binary = await open(forwarding);
        try { binary.step({...event,text:undefined,bytes:new Uint8Array([1,2,3])}); }
        catch { mode=true; } finally { binary.close(); }
        return {text,range,quota,mode};
    },{forwarding,badForward});
    assert.deepEqual(forwarded,{text:"bc",range:true,quota:true,mode:true});
    const rejectedTurns = await page.evaluate(
        async (fixtures) => {
            const { start } = await import("./session.mjs");
            const errors = [];
            for (const f of fixtures) {
                await new Promise(async (resolve, reject) => {
                    try {
                        await start(
                            Uint8Array.from(f.bytes),
                            f.descriptor,
                            document.createElement("div"),
                            {},
                            {
                                onError: (e) => {
                                    errors.push(e.message);
                                    resolve();
                                },
                            },
                        );
                        setTimeout(() => reject(Error("turn did not fail")), 4000);
                    } catch (e) {
                        reject(e);
                    }
                });
            }
            return errors;
        },
        [malformed, incomplete, commandQuota],
    );
    assert.match(rejectedTurns[0], /encoded data|encoding|UTF-8/i);
    assert.match(rejectedTurns[1], /invalid turn/);
    assert.match(rejectedTurns[2], /command budget exceeded/);
    function sint(n) {
        const out = [];
        for (;;) {
            let b = n & 127;
            n >>= 7;
            const done = (n === 0 && !(b & 64)) || (n === -1 && b & 64);
            out.push(b | (done ? 0 : 128));
            if (done) return out;
        }
    }
    const constant = (n) => [65, ...sint(n)];
    const command = (op, ...args) => [
        ...[op, ...args, ...Array(6 - args.length).fill(0), 0].flatMap(constant),
        16,
        1,
        16,
        2,
    ];
    const imports = [
        ["wire_kind", 0, true],
        ["wire_begin", 8, false],
        ["wire_finish", 0, false],
    ];
    // Spin on input so network completions accumulate while the Worker is busy.
    const inputSetup = [...command(4, 1, 0), ...command(23, 1, 0, 2)];
    const floodGuest = fixture([...inputSetup, 65, 0], imports);
    const byteGuest = fixture(
        [
            16,
            0,
            ...constant(11),
            70,
            4,
            64,
            3,
            64,
            12,
            0,
            11,
            11,
            ...inputSetup,
            ...Array.from({ length: 6 }, (_, i) => command(100, 20 + i, 0, 1, 30000, 1)).flat(),
            65,
            0,
        ],
        imports,
    );
    const floodResult = await page.evaluate(async (f) => {
        const { start } = await import("./session.mjs");
        const root = document.createElement("div");
        document.body.append(root);
        let error;
        const app = await start(
            Uint8Array.from(f.bytes),
            f.descriptor,
            root,
            { grants: ["ui"] },
            {
                onError: (e) => (error = e.message),
            },
        );
        while (!root.querySelector("input") && !error) await new Promise((r) => setTimeout(r, 10));
        const input = root.querySelector("input");
        for (let i = 0; i < 129; i++) input.dispatchEvent(new Event("input"));
        const result = { error, closed: app.stats().closed };
        app.close();
        root.remove();
        return result;
    }, floodGuest);
    assert.match(floodResult.error, /event queue full/);
    assert.equal(floodResult.closed, true);
    let unblock;
    const gate = new Promise((resolve) => (unblock = resolve));
    await page.route("**/security-bytes", async (route) => {
        await gate;
        await route.fulfill({
            status: 200,
            contentType: "application/octet-stream",
            body: Buffer.alloc(1048576),
        });
    });
    const byteResult = page.evaluate(async (f) => {
        const { start } = await import("./session.mjs");
        const root = document.createElement("div");
        document.body.append(root);
        let resolve;
        const error = new Promise((r) => (resolve = r));
        const app = await start(
            Uint8Array.from(f.bytes),
            f.descriptor,
            root,
            {
                grants: ["ui", "network"],
                endpoints: { 1: "/security-bytes" },
            },
            { timeoutMs: 15000, onError: (e) => resolve(e.message) },
        );
        while (!root.querySelector("input") && !app.stats().closed)
            await new Promise((r) => setTimeout(r, 10));
        root.querySelector("input")?.dispatchEvent(new Event("input"));
        window.securityByteApp = { app, root, error };
    }, byteGuest);
    await byteResult;
    unblock();
    const byteError = await page.evaluate(async () => {
        const { app, root, error } = window.securityByteApp;
        const result = await error;
        app.close();
        root.remove();
        delete window.securityByteApp;
        return result;
    });
    assert.match(byteError, /event byte queue full/);
    console.log("Chromium scalar byte/packed-word read timings (ms):", result.timings);
};

module.exports.fixture = fixture;
