// Run against the packaged guest with verify.cjs. Each mode gets a new database.
module.exports = async ({ page, assert }) => {
    const reports = [];
    for (const worker of [false, true]) {
        const report = await page.evaluate(async (worker) => {
            const { start } = await import("./session.mjs");
            const { createTransport } = await import("./transport.mjs");
            const bytes = await (await fetch("./app.wasm")).arrayBuffer();
            const descriptor = await (await fetch("./app.web.json")).json();
            const policy = await (await fetch("./policy.json")).json();
            policy.storage.keys = [1, 3];
            policy.storage.namespace += worker ? "-worker" : "-page";
            const name = "memobits:" + policy.storage.namespace;
            const boundary = "🌱".repeat(1024);
            const oversized = boundary + "!";
            const encode = (s) => new TextEncoder().encode(s);
            const request = (r) => new Promise((resolve, reject) => {
                r.onsuccess = () => resolve(r.result);
                r.onerror = () => reject(r.error);
            });
            const open = indexedDB.open(name, 1);
            open.onupgradeneeded = () => open.result.createObjectStore("values");
            const db = await request(open);
            const seed = db.transaction("values", "readwrite").objectStore("values");
            seed.put(encode(boundary), 1);
            seed.put(encode("private"), 2);
            await request(seed.put(encode(oversized), 3));
            db.close();

            const root = document.querySelector("main");
            const errors = [], results = [], accesses = [];
            const store = IDBObjectStore.prototype;
            const originals = { get: store.get, put: store.put, delete: store.delete };
            let app, closedAt;
            for (const [op, original] of Object.entries(originals)) {
                store[op] = function (...args) {
                    const key = args[op === "put" ? 1 : 0];
                    accesses.push([op, key]);
                    const r = original.apply(this, args);
                    // Close after issuing the real request, before it can commit.
                    if (op === "put") queueMicrotask(() => {
                        app.close();
                        closedAt = results.length;
                    });
                    return r;
                };
            }
            async function until(predicate) {
                for (let i = 0; i < 500; i++) {
                    if (errors.length) throw Error(errors.join(", "));
                    if (predicate()) return;
                    await new Promise((resolve) => setTimeout(resolve, 10));
                }
                throw Error("notebook timed out: " + root.textContent);
            }
            let slots;
            try {
                app = await start(bytes, descriptor, root, policy, {
                    worker,
                    onError: (e) => errors.push(e.message),
                    onResult: (r) => results.push(r),
                });
                await until(() => results.length >= 4);
                const editors = [...root.querySelectorAll("textarea")];
                slots = editors.map((el) => ({
                    status: el.parentElement.lastElementChild.textContent,
                    disabled: [...el.parentElement.querySelectorAll("textarea,button")].map((n) => n.disabled),
                    value: el.value === boundary ? "boundary" : el.value === "" ? "empty" : "unexpected",
                }));
                for (const el of editors.slice(1)) {
                    for (const button of el.parentElement.querySelectorAll("button:disabled")) button.click();
                }
                editors[0].value = "must roll back";
                editors[0].dispatchEvent(new Event("input"));
                editors[0].parentElement.querySelector("button").click();
                await until(() => closedAt !== undefined);
            } finally {
                app?.close();
                Object.assign(store, originals);
            }
            // A subsequent transaction waits for the interrupted writer.
            const reopened = await request(indexedDB.open(name, 1));
            const values = await request(reopened.transaction("values").objectStore("values").getAll());
            reopened.close();
            const unchanged = values.length === 3 && values.every((v, i) =>
                new TextDecoder().decode(v) === [boundary, "private", oversized][i]);

            // Inject individual failures at the wire boundary without changing
            // session delivery, policy or the shipped broker.
            const thread = worker ? new Worker("./worker.mjs", { type: "module" }) : undefined;
            const transport = worker ? undefined : await createTransport(bytes, descriptor);
            const send = (message) => new Promise((resolve, reject) => {
                thread.onmessage = ({ data }) => data.type === "error" ? reject(Error(data.error)) : resolve(data);
                thread.onerror = () => reject(Error("fixture worker failed"));
                thread.postMessage(message);
            });
            const step = async (kind, id, status = 0, text = "") => {
                const event = { kind, id, status, text };
                const batch = worker ? await send({ type: "step", event }) : transport.step(event);
                return batch.commands.map(({ op, args, text }) => [op, args[0], args[3], text]);
            };
            const failures = [];
            let retry, rejectedFlag;
            try {
                if (worker) await send({ type: "init", bytes, descriptor });
                await step(0, 0);
                rejectedFlag = await step(3, 42, 4);
                failures.push(await step(2, 101, 3));
                failures.push(await step(2, 102, 0, oversized));
                await step(2, 103, 5);
                await step(11, 32, 0, "draft");
                for (const [kind, id, status] of [
                    [3, 503, 1], [56, 503, 5], [3, 203, 1], [56, 203, 5],
                    [3, 403, 1], [2, 403, 3], [3, 303, 1], [2, 303, 3],
                ]) {
                    await step(10, id === 303 ? 34 : 33);
                    if (id === 203 || id === 403) await step(56, 503);
                    if (id === 403) await step(56, 203, 0, "draft");
                    failures.push(await step(kind, id, status));
                }
                retry = [await step(10, 33), await step(56, 503), await step(56, 203, 0, "draft"),
                    await step(2, 403), await step(10, 34), await step(2, 303)];
            } finally {
                thread?.terminate();
                transport?.close?.();
            }
            return { slots, accesses, unchanged, failures, retry, rejectedFlag, errors, results, closedAt,
                handles: app.stats().handles, children: root.childElementCount };
        }, worker);
        console.log(worker ? "Worker" : "page", report.slots, report.accesses, report.results);
        reports.push(report);
    }
    for (const report of reports) {
        assert.deepEqual(report.slots, [
            { status: "Loaded", disabled: [false, false, false], value: "boundary" },
            { status: "Load failed", disabled: [true, true, true], value: "empty" },
            { status: "Stored note exceeds 4096 bytes", disabled: [true, true, true], value: "empty" },
        ]);
        assert.deepEqual(report.accesses.sort(), [["get", 1], ["get", 3], ["put", 1]]);
        assert.ok(report.unchanged);
        assert.deepEqual(report.errors, []);
        assert.deepEqual(report.rejectedFlag, []);
        assert.equal(report.handles, 0);
        assert.equal(report.children, 0);
        assert.equal(report.results.length, report.closedAt);
        assert.ok(report.results.every((r) => r === 0));
        const update = (id, text) => [20, id, 0, text];
        const enabled = [32, 33, 34].map((id) => [22, id, 0, ""]);
        assert.deepEqual(report.failures[0], [update(15, "Load failed")]);
        assert.deepEqual(report.failures[1], [update(25, "Stored note exceeds 4096 bytes")]);
        for (const [i, batch] of report.failures.slice(2).entries()) {
            assert.deepEqual(batch, [...enabled, update(35, i < 6 ? "Save failed" : "Delete failed")]);
        }
        assert.deepEqual(report.retry.map((batch) => batch.at(-1)), [
            [321, 503, 0, ""], [321, 203, 0, ""], [111, 403, 0, "draft"],
            update(35, "Saved"), [112, 303, 0, ""], update(35, "Deleted"),
        ]);
    }
};
