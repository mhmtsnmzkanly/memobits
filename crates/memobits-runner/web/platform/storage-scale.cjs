// Exercise the browser broker directly so no guest pages contribute to measurements.
module.exports = async ({ page, base, assert }) => {
    const samples = await page.evaluate(async (base) => {
        const { createBroker } = await import(new URL("./broker.mjs", base).href);
        const namespace = "scale-" + crypto.randomUUID();
        const name = "memobits:" + namespace;
        const request = (r) => new Promise((resolve, reject) => {
            r.onsuccess = () => resolve(r.result);
            r.onerror = () => reject(r.error);
        });
        const opening = indexedDB.open(name, 1);
        opening.onupgradeneeded = () => opening.result.createObjectStore("values");
        const db = await request(opening);
        const original = IDBObjectStore.prototype.getAllKeys;
        const samples = [];
        try {
            const tx = db.transaction("values", "readwrite");
            const store = tx.objectStore("values");
            const value = new Uint8Array([1]);
            for (let i = 0; i < 8192; i++) store.put(value, i);
            for (let i = 0; i < 16384; i++) store.put(value, [1, i]);
            store.put(new Uint8Array(65537), [1, 0]);
            store.put(value, 2147483647);
            await new Promise((resolve, reject) => {
                tx.oncomplete = resolve;
                tx.onabort = () => reject(tx.error);
            });
            const root = document.createElement("div");
            document.body.append(root);
            let finish;
            const result = new Promise((resolve) => { finish = resolve; });
            const reader = createBroker(root, {
                grants: ["storage", "streams"],
                storage: { namespace, keys: [1] },
            }, finish);
            try {
                if (reader.command({ op: 126, args: [1, 1, 0, 0, 0, 0], text: "" }) !== 0)
                    throw Error("chunk read rejected");
                const event = await result;
                if (event.kind !== 2 || event.status !== 3 || event.bytes?.length)
                    throw Error("oversized Web chunk");
            } finally {
                reader.close();
                root.remove();
            }
            async function run(keys, cancel = false) {
                const events = [];
                const root = document.createElement("div");
                document.body.append(root);
                const broker = createBroker(root, { grants: ["storage"], storage: { namespace, keys } },
                    (event) => events.push(event));
                const sample = { size: keys.length, cancel, pages: 0, peakKeys: 0, chunks: 0,
                    heapBefore: performance.memory.usedJSHeapSize, heapPeak: 0 };
                IDBObjectStore.prototype.getAllKeys = function (...args) {
                    const r = original.apply(this, args);
                    r.addEventListener("success", () => {
                        sample.pages++;
                        sample.peakKeys = Math.max(sample.peakKeys, r.result.length);
                        for (const k of r.result) if (Array.isArray(k)) sample.chunks++;
                        sample.heapPeak = Math.max(sample.heapPeak, performance.memory.usedJSHeapSize);
                        if (cancel) broker.close();
                    });
                    return r;
                };
                try {
                    const status = broker.command({ op: 113, args: [1, 0, 0, 0, 0, 0], text: "" });
                    if (status !== 0) throw Error("enumeration rejected " + status);
                    for (let i = 0; i < 1100 && !(cancel ? sample.pages : events.length); i++)
                        await new Promise((resolve) => setTimeout(resolve, 10));
                    await new Promise((resolve) => setTimeout(resolve, 50));
                    if (events.length !== (cancel ? 0 : 1)) throw Error("unexpected completion count");
                    if (!cancel) {
                        const e = events[0];
                        const expected = keys.filter((k) => k < 8192 || k === 2147483647).sort((a, b) => a - b);
                        if (expected.length > 4096) {
                            if (e.status !== 4 || e.bytes?.length || e.x) throw Error("overflow");
                        } else {
                            if (e.status || e.x !== expected.length || e.bytes.length !== e.x * 4)
                                throw Error("key count");
                            const view = new DataView(e.bytes.buffer, e.bytes.byteOffset);
                            if (expected.some((k, i) => view.getInt32(i * 4, true) !== k))
                                throw Error("key order or permissions");
                        }
                    }
                    samples.push(sample);
                } finally {
                    broker.close();
                    root.remove();
                }
            }
            await run([2147483647, 10000, 8191, 256, 255, 0]);
            const keys = Array.from({ length: 4097 }, (_, i) => i);
            await run(keys.slice(0, 4096));
            await run(keys);
            await run([1], true);
            return samples;
        } finally {
            IDBObjectStore.prototype.getAllKeys = original;
            db.close();
            await request(indexedDB.deleteDatabase(name));
        }
    }, base);
    console.log("IndexedDB enumeration", JSON.stringify(samples));
    for (const sample of samples) {
        assert.ok(sample.peakKeys > 0 && sample.peakKeys <= 256);
        assert.equal(sample.chunks, 0);
        if (sample.cancel) assert.equal(sample.pages, 1);
    }
};
