// Run the same import-free roots inline and on separate dedicated Workers.
const {chromium} = require("playwright");
const fs = require("node:fs");
const path = require("node:path");
const {execFileSync} = require("node:child_process");

async function check({good, stuck}) {
    const {createTaskGroup} = await import("/crates/memobits-runner/web/task-group.mjs");
    const {timers, protocol} = await import("/benchmarks/async-session/group.mjs");
    const bytes = new Uint8Array(good);
    function assert(ok, message) { if (!ok) throw Error(message); }
    function throws(fn, pattern) {
        try { fn(); } catch (e) { if (pattern.test(e.message)) return; throw e; }
        throw Error("Expected " + pattern);
    }
    async function rejects(result, name) {
        try { await result; } catch (e) { if (e.name === name) return; throw e; }
        throw Error("Expected " + name);
    }
    for (const worker of [false, true]) {
        assert(String(await timers(bytes, worker)) === "42,42", "timer results");
        let dispatched = 0;
        const reentrant = createTaskGroup(bytes, {
            worker, requestTimeoutMs: 100,
            onRequest() { dispatched++; },
        });
        try {
            const canceled = reentrant.start({...protocol("line"), decode() {
                return {kind: "request", ticket: 1, get value() {
                    canceled.cancel();
                    return 2;
                }};
            }});
            await rejects(canceled.result, "AbortError");
            assert(!dispatched && !reentrant.size, "dispatched after decode canceled");
            let reads = 0;
            const once = reentrant.start({...protocol("line"), decode() {
                return {kind: "done", get value() { return ++reads === 1 ? 42 : NaN; }};
            }});
            assert(await once.result === 42 && reads === 1, "read decoded value twice");
        } finally { await reentrant.close(); }
        const requests = new Map();
        const group = createTaskGroup(bytes, {
            worker, maxRoots: 2, turnsPerTick: 1,
            onRequest(request) {
                requests.set(request.id, request);
                request.signal.addEventListener("abort", () => requests.delete(request.id), {once: true});
            },
        });
        async function pending(root) {
            const limit = performance.now() + 3000;
            while (!requests.has(root.id)) {
                assert(performance.now() < limit, "missing request " + root.id);
                await new Promise(resolve => setTimeout(resolve, 1));
            }
            return requests.get(root.id);
        }
        try {
            if (!worker) {
                // Resolve both requests in one turn. Both continuations are
                // ready together and must resume in reply order, one per tick.
                const order = [];
                const track = label => {
                    const base = protocol("line");
                    return group.start({...base, decode(code) {
                        if (code === 122) {
                            order.push(label);
                        }
                        return base.decode(code);
                    }});
                };
                const a = track("a"), b = track("b");
                const [ra, rb] = await Promise.all([pending(a), pending(b)]);
                rb.reply(2);
                ra.reply(2);
                // Enqueue a marker after the first tick is scheduled but
                // before that tick can schedule the next batch.
                queueMicrotask(() => setTimeout(() => order.push("timer"), 0));
                await Promise.all([pending(a), pending(b)]);
                assert(String(order) === "b,timer,a", "unfair turn order " + order);
                const done = Promise.allSettled([a.result, b.result]);
                a.cancel();
                b.cancel();
                await done;
            }
            const first = group.start(protocol("line"));
            const tree = group.start(protocol("tree"));
            throws(() => group.start(protocol("line")), /full/);
            const [stale, request] = await Promise.all([pending(first), pending(tree)]);
            const cancelled = rejects(first.result, "AbortError");
            assert(first.cancel() && !first.cancel(), "cancel twice");
            await cancelled;
            assert(stale.signal.aborted && !stale.reply(2), "late cancellation");
            const replacement = group.start(protocol("line"));
            const next = await pending(replacement);
            assert(!stale.reply(2) && !request.reply(-1), "invalid reply");
            // The second pending delay must be a single digit. Trigger a
            // guest assertion in just this root and finish the other one.
            const trap = rejects(replacement.result, worker ? "Error" : "RuntimeError");
            assert(next.reply(10), "trap reply");
            await trap;
            assert(!next.reply(2) && group.size === 1, "trap cleanup");
            for (const value of [2, 2, 38]) {
                const req = await pending(tree);
                assert(req.reply(value) && !req.reply(value), "one-shot reply");
                assert(req.signal.aborted, "request not retired");
            }
            assert(await tree.result === 42, "independent completion");
            const last = group.start(protocol("line"));
            const lost = await pending(last);
            const closed = group.close();
            assert(group.close() === closed, "close identity");
            await closed;
            await rejects(last.result, "AbortError");
            assert(!lost.reply(2) && !requests.size && !group.size, "leaked work");
            throws(() => group.start(protocol("line")), /closed/);
        } finally { await group.close(); }

        for (const [maxPolls, failure] of [[1, "RangeError"], [100, "TimeoutError"]]) {
            const bounded = createTaskGroup(bytes, {worker, maxPolls, requestTimeoutMs: 30, onRequest() {}});
            try { await rejects(bounded.start(protocol("tree")).result, failure); }
            finally { await bounded.close(); }
        }
    }

    for (const abort of [false, true]) {
        const group = createTaskGroup(new Uint8Array(stuck), {
            worker: true, timeoutMs: 1500, turnsPerTick: 1,
            onRequest({id, reply, value}) {
                reply(value === 4 ? 38 : 2);
                if (id === stalled.id && abort) setTimeout(stalled.cancel, 100);
            },
        });
        const stalled = group.start(protocol("tree"));
        const sibling = group.start(protocol("line"));
        try {
            const [answer] = await Promise.all([
                sibling.result, rejects(stalled.result, abort ? "AbortError" : "TimeoutError"),
            ]);
            assert(answer === 42 && !group.size, "stalled sibling");
        } finally { await group.close(); }
    }
}

(async () => {
    const temp = fs.mkdtempSync(path.join(require("node:os").tmpdir(), "mb-task-group-"));
    let browser;
    try {
        fs.cpSync(path.join(__dirname, "src"), path.join(temp, "src"), {recursive: true});
        fs.copyFileSync(path.join(__dirname, "project.toml"), path.join(temp, "project.toml"));
        const file = path.join(temp, "src/jobs.mb");
        const source = fs.readFileSync(file, "utf8");
        const modified = source.replace("    let input:", "    loop if ticket == 1 { }\n    let input:");
        if (source === modified) throw Error("Missing tree poll");
        fs.writeFileSync(file, modified);
        const stuck = path.join(temp, "stuck.wasm");
        execFileSync(process.argv[3] || "mb", ["build", "--lib", "--core", "--session",
            "--project", path.join(temp, "project.toml"), "--output", stuck]);
        browser = await chromium.launch();
        const page = await browser.newPage();
        await page.route("**/*", route => {
            const name = new URL(route.request().url()).pathname.slice(1);
            if (!name) return route.fulfill({contentType: "text/html", body: "<!doctype html>"});
            if (!/^(benchmarks\/async-session\/group|crates\/memobits-runner\/web\/(task-group|list-session|worker-session|state-worker))\.mjs$/.test(name)) {
                return route.abort();
            }
            const sdk = process.argv[4];
            const source = sdk && name.startsWith("crates/memobits-runner/web/")
                ? path.join(sdk, path.basename(name)) : name;
            return route.fulfill({contentType: "text/javascript", path: source});
        });
        await page.goto("http://localhost/");
        await page.evaluate(check, {good: [...fs.readFileSync(process.argv[2])], stuck: [...fs.readFileSync(stuck)]});
        console.log("Task groups passed on page and Workers, including deadline and abort");
    } finally {
        fs.rmSync(temp, {recursive: true, force: true});
        await browser?.close();
    }
})().catch(error => { console.error(error); process.exitCode = 1; });
