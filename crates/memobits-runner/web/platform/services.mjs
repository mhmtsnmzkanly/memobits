import { ensureResponseOk } from "./http-response.mjs";
const LIMIT = 1048576,
    MAX = 16,
    MAX_ID = 2147483647;
const validId = (id) => Number.isInteger(id) && id > 0 && id <= MAX_ID;
const fail = (n) => {
    throw n;
};
const enc = new TextEncoder(),
    dec = new TextDecoder("utf-8", { fatal: true, ignoreBOM: true });
const methods = ["GET", "POST", "PUT", "PATCH", "DELETE"];
export function install(ctx) {
    const { policy } = ctx;
    const tasks = new Map(),
        sockets = new Map(),
        files = new Map(),
        urls = new Set();
    const streams = new Map();
    const CHUNK = 65536;
    function stream(id, type) {
        const s = streams.get(id);
        if (!s || s.type !== type || s.busy) fail(2);
        return s;
    }
    function reserve(id) {
        if (!validId(id) || streams.has(id)) fail(2);
        if (streams.size >= MAX) fail(4);
    }
    const grants = new Set(policy.grants || []);
    const routes = new Map(
        Object.entries(policy.endpoints || {}).map(([k, v]) => [Number(k), String(v)]),
    );
    const wsRoutes = new Map(
        Object.entries(policy.sockets || {}).map(([k, v]) => [Number(k), String(v)]),
    );
    const origins = new Set([location.origin, ...(policy.origins || [])]);
    const space =
        policy.storage &&
        typeof policy.storage.namespace === "string" &&
        /^[a-zA-Z0-9_-]{1,80}$/.test(policy.storage.namespace)
            ? { name: policy.storage.namespace, keys: new Set(policy.storage.keys || []) }
            : null;
    const allowedMethods = new Map(
        Object.entries(policy.httpMethods || {}).map(([k, v]) => [Number(k), new Set(v)]),
    );
    let closed = false,
        db = null,
        opening = null,
        starts = [],
        picking = false;
    const need = (grant) => {
        if (!grants.has(grant)) fail(1);
    };
    const emit = (...args) => {
        if (!closed) ctx.emit(...args);
    };
    function endpoint(map, key, ws = false) {
        if (!map.has(key)) fail(1);
        let u;
        try {
            u = new URL(map.get(key), location.href);
        } catch {
            fail(2);
        }
        const loop = ["localhost", "127.0.0.1", "[::1]"].includes(u.hostname);
        if (
            u.username ||
            u.password ||
            u.hash ||
            !(ws
                ? u.protocol === "wss:" || (loop && u.protocol === "ws:")
                : u.protocol === "https:" || (loop && u.protocol === "http:"))
        )
            fail(1);
        const origin = ws ? u.origin.replace(/^ws/, "http") : u.origin;
        if (!origins.has(origin)) fail(1);
        return u.href;
    }
    function rate() {
        const now = Date.now();
        starts = starts.filter((t) => now - t < 10000);
        if (starts.length >= 32) fail(4);
        starts.push(now);
    }
    function begin(id, work, timeout = 10000) {
        if (!validId(id) || tasks.has(id)) fail(2);
        if (tasks.size >= MAX) fail(4);
        if (!Number.isInteger(timeout) || timeout < 1 || timeout > 30000) fail(2);
        const controller = new AbortController();
        const task = { controller, timer: 0 };
        const finish = (status, value = {}) => {
            if (tasks.get(id) !== task) return;
            tasks.delete(id);
            clearTimeout(task.timer);
            emit(2, id, status, value.text || "", value.bytes, value.x || 0, value.y || 0);
        };
        task.timer = setTimeout(() => {
            controller.abort();
            finish(3);
        }, timeout);
        tasks.set(id, task);
        Promise.resolve()
            .then(() => {
                if (closed || controller.signal.aborted) fail(3);
                return work(controller.signal);
            })
            .then(
                (v) => finish(0, v || {}),
                (err) => finish(Number.isInteger(err) && err >= 1 && err <= 5 ? err : 3),
            );
    }
    function key(k) {
        if (!space || !space.keys.has(k) || !Number.isInteger(k) || k < 0) fail(1);
        return k;
    }
    function database() {
        if (closed) return Promise.reject(3);
        if (db) return Promise.resolve(db);
        if (!opening)
            opening = new Promise((resolve, reject) => {
                let abandoned = false;
                const req = indexedDB.open("memobits:" + space.name, 1);
                req.onupgradeneeded = () => {
                    if (closed || abandoned) {
                        req.transaction?.abort();
                        return;
                    }
                    req.result.createObjectStore("values");
                };
                req.onerror = () => {
                    abandoned = true;
                    reject(3);
                };
                req.onblocked = () => {
                    abandoned = true;
                    reject(3);
                };
                req.onsuccess = () => {
                    if (closed || abandoned) {
                        req.result.close();
                        reject(3);
                    } else {
                        db = req.result;
                        db.onversionchange = () => {
                            db.close();
                            db = null;
                            opening = null;
                        };
                        resolve(db);
                    }
                };
            }).catch((e) => {
                opening = null;
                throw e;
            });
        return opening;
    }
    async function transaction(mode, action, signal) {
        const d = await database();
        if (closed || signal.aborted) fail(3);
        return new Promise((resolve, reject) => {
            const tx = d.transaction("values", mode),
                store = tx.objectStore("values");
            let value;
            const abort = () => {
                try {
                    tx.abort();
                } catch {}
            };
            signal.addEventListener("abort", abort, { once: true });
            tx.oncomplete = () => {
                signal.removeEventListener("abort", abort);
                resolve(value);
            };
            tx.onabort = tx.onerror = () => {
                signal.removeEventListener("abort", abort);
                reject(3);
            };
            try {
                action(store, (v) => {
                    value = v;
                });
            } catch (e) {
                abort();
                reject(e);
            }
        });
    }
    const pack = (v, binary) => (binary ? { bytes: new Uint8Array(v) } : { text: dec.decode(v) });
    async function responseBytes(response, signal) {
        if (!response.ok) {
            await response.body?.cancel();
            fail(3);
        }
        if (Number(response.headers.get("content-length")) > LIMIT) {
            await response.body?.cancel();
            fail(4);
        }
        const reader = response.body?.getReader();
        if (!reader) return new Uint8Array();
        const chunks = [];
        let size = 0;
        try {
            while (true) {
                if (signal.aborted) fail(3);
                const { done, value } = await reader.read();
                if (done) break;
                size += value.length;
                if (size > LIMIT) {
                    await reader.cancel();
                    fail(4);
                }
                chunks.push(value);
            }
        } finally {
            reader.releaseLock();
        }
        const result = new Uint8Array(size);
        let offset = 0;
        for (const c of chunks) {
            result.set(c, offset);
            offset += c.length;
        }
        return result;
    }
    function command(op, args, text = "", bytes = new Uint8Array()) {
        if (closed) fail(3);
        if (
            !Array.isArray(args) ||
            args.length !== 6 ||
            !args.every((n) => Number.isInteger(n) && n >= -2147483648 && n <= MAX_ID) ||
            typeof text !== "string" ||
            !(bytes instanceof Uint8Array)
        )
            fail(2);
        if (enc.encode(text).length > LIMIT || bytes.length > LIMIT) fail(4);
        if (text && bytes.length) fail(2);
        const [id, a, b, c, d, e] = args;
        if (op >= 120 && op <= 131) need("streams");
        const data = bytes.slice();
        if (op === 100) {
            need("network");
            if (
                !methods[a] ||
                ![0, 1].includes(d) ||
                c < 1 ||
                c > 30000 ||
                (a === 0 && (text || data.length))
            )
                fail(2);
            if (!(allowedMethods.get(b) || new Set(["GET"])).has(methods[a])) fail(1);
            const url = endpoint(routes, b),
                body = data.length ? data : text || undefined;
            const now = Date.now();
            starts = starts.filter((t) => now - t < 10000);
            if (starts.length >= 32) fail(4);
            starts.push(now);
            if (a === 0 && body !== undefined) fail(2);
            begin(
                id,
                async (signal) => {
                    const value = await responseBytes(
                        await fetch(url, {
                            method: methods[a],
                            body,
                            credentials: "omit",
                            redirect: "error",
                            referrerPolicy: "no-referrer",
                            mode: "cors",
                            signal,
                        }),
                        signal,
                    );
                    return d ? { bytes: value } : { text: dec.decode(value) };
                },
                c,
            );
        } else if (op === 101) {
            need("websocket");
            if (!validId(id) || sockets.has(id)) fail(2);
            if (sockets.size >= MAX) fail(4);
            const url = endpoint(wsRoutes, a, true),
                ws = new WebSocket(url);
            ws.binaryType = "arraybuffer";
            sockets.set(id, ws);
            const timer = setTimeout(() => {
                if (ws.readyState === 0) ws.close();
            }, 10000);
            ws._mbTimer = timer;
            ws.onopen = () => {
                clearTimeout(timer);
                emit(30, id, 0);
            };
            ws.onmessage = (ev) => {
                if (typeof ev.data === "string") {
                    if (enc.encode(ev.data).length > LIMIT) {
                        ws.close(4009);
                        return;
                    }
                    emit(31, id, 0, ev.data);
                } else {
                    const v = new Uint8Array(ev.data);
                    if (v.length > LIMIT) {
                        ws.close(4009);
                        return;
                    }
                    emit(31, id, 0, "", v);
                }
            };
            ws.onclose = (ev) => {
                clearTimeout(timer);
                sockets.delete(id);
                emit(32, id, ev.wasClean ? 0 : 3, "", undefined, ev.code);
            };
            ws.onerror = () => {};
        } else if (op === 102) {
            need("websocket");
            const ws = sockets.get(id);
            if (
                !ws ||
                ws.readyState !== 1 ||
                ![0, 1].includes(a) ||
                (a === 0 && data.length) ||
                (a === 1 && text.length)
            )
                fail(2);
            if (ws.bufferedAmount + data.length + enc.encode(text).length > LIMIT) fail(4);
            ws.send(a ? data : text);
        } else if (op === 103) {
            need("websocket");
            const ws = sockets.get(id);
            if (!ws) fail(2);
            ws.close();
        } else if (op === 104 || op === 128) {
            need("files");
            if (!validId(id) || files.has(id)) fail(2);
            if (picking || files.size >= MAX) fail(4);
            begin(
                id,
                (signal) =>
                    new Promise((resolve, reject) => {
                        const input = document.createElement("input");
                        input.type = "file";
                        input.hidden = true;
                        const clean = () => {
                            picking = false;
                            input.onchange = null;
                            input.oncancel = null;
                            input.remove();
                        };
                        signal.addEventListener(
                            "abort",
                            () => {
                                clean();
                                reject(3);
                            },
                            { once: true },
                        );
                        input.oncancel = () => {
                            clean();
                            reject(5);
                        };
                        input.onchange = () => {
                            const f = input.files?.[0];
                            clean();
                            if (closed || signal.aborted) {
                                reject(3);
                                return;
                            }
                            if (!f) {
                                reject(5);
                                return;
                            }
                            if ((op === 104 && f.size > LIMIT) || f.size > MAX_ID) {
                                reject(4);
                                return;
                            }
                            files.set(id, f);
                            resolve({ text: f.name, x: id, y: f.size });
                        };
                        ctx.root.appendChild(input);
                        input.click();
                    }),
                30000,
            );
            picking = true;
        } else if (op === 105) {
            need("files");
            const f = files.get(a);
            if (!f) fail(2);
            if (f.size > LIMIT) fail(4);
            begin(id, async () => ({ bytes: new Uint8Array(await f.arrayBuffer()) }));
        } else if (op === 106) {
            need("downloads");
            const name = policy.fileNames?.[id] || "download.bin";
            if (typeof name !== "string" || !/^[a-zA-Z0-9_. -]{1,100}$/.test(name)) fail(1);
            if (urls.size >= MAX) fail(4);
            const url = URL.createObjectURL(new Blob([data.length ? data : text]));
            urls.add(url);
            const link = document.createElement("a");
            link.href = url;
            link.download = name;
            ctx.root.appendChild(link);
            link.click();
            link.remove();
            setTimeout(() => {
                URL.revokeObjectURL(url);
                urls.delete(url);
            }, 1000);
        } else if (op === 107) {
            need("files");
            if (!files.delete(id)) fail(2);
        } else if (op === 120) {
            need("network");
            reserve(id);
            const url = endpoint(routes, a);
            if (!(allowedMethods.get(a) || new Set(["GET"])).has("GET")) fail(1);
            rate();
            const s = { type: "response", controller: new AbortController(), busy: true };
            streams.set(id, s);
            try {
                begin(
                    id,
                    async (signal) => {
                        const abort = () => s.controller.abort();
                        signal.addEventListener("abort", abort, { once: true });
                        try {
                            const r = await fetch(url, {
                                credentials: "omit",
                                redirect: "error",
                                referrerPolicy: "no-referrer",
                                mode: "cors",
                                signal: s.controller.signal,
                            });
                            if (!r.ok || !r.body) fail(3);
                            try {
                                s.reader = r.body.getReader({ mode: "byob" });
                                s.byob = true;
                            } catch {
                                await r.body.cancel().catch(() => {});
                                fail(3);
                            }
                            if (s.controller.signal.aborted) fail(3);
                            s.busy = false;
                            return { x: id };
                        } catch (e) {
                            if (streams.get(id) === s) streams.delete(id);
                            s.controller.abort();
                            throw e;
                        } finally {
                            signal.removeEventListener("abort", abort);
                        }
                    },
                    b,
                );
            } catch (e) {
                streams.delete(id);
                s.controller.abort();
                throw e;
            }
        } else if (op === 121) {
            need("network");
            const s = stream(a, "response");
            if (b < 1 || b > CHUNK) fail(2);
            s.busy = true;
            try {
                begin(id, async (signal) => {
                    const abort = () => s.controller.abort();
                    signal.addEventListener("abort", abort, { once: true });
                    try {
                        while (!s.rest?.length && !s.done) {
                            const r = await s.reader.read(new Uint8Array(b));
                            s.done = r.done;
                            s.rest = r.value;
                        }
                        if (s.controller.signal.aborted) fail(3);
                        const chunk = s.rest?.slice(0, b) || new Uint8Array();
                        s.rest = s.rest?.subarray(chunk.length);
                        return { bytes: chunk, x: s.done && !s.rest?.length ? 1 : 0 };
                    } catch (e) {
                        if (streams.get(a) === s) streams.delete(a);
                        s.controller.abort();
                        throw e;
                    } finally {
                        s.busy = false;
                        signal.removeEventListener("abort", abort);
                    }
                });
            } catch (e) {
                s.busy = false;
                throw e;
            }
        } else if (op === 122) {
            const s = streams.get(id);
            if (!s) fail(2);
            streams.delete(id);
            s.controller.abort();
            s.reader?.cancel().catch(() => {});
            s.writer?.abort().catch(() => {});
        } else if (op === 123) {
            need("files");
            const f = files.get(a);
            if (!f || b < 0 || b > f.size || c < 1 || c > CHUNK) fail(2);
            begin(id, async (signal) => {
                const v = new Uint8Array(await f.slice(b, b + c).arrayBuffer());
                if (signal.aborted) fail(3);
                return { bytes: v, x: b + v.length === f.size ? 1 : 0 };
            });
        } else if (op === 124) {
            need("network");
            if (b < 0 || !data.length || data.length > CHUNK || text) fail(2);
            if (!(allowedMethods.get(a) || new Set()).has("POST")) fail(1);
            const url = endpoint(routes, a);
            rate();
            begin(id, async (signal) => {
                const r = await fetch(url, {
                    method: "POST",
                    body: data,
                    credentials: "omit",
                    redirect: "error",
                    referrerPolicy: "no-referrer",
                    mode: "cors",
                    signal,
                    headers: {
                        "Content-Type": "application/octet-stream",
                        "X-Memobits-Chunk": String(b),
                    },
                });
                await ensureResponseOk(r);
                await r.body?.cancel();
            });
        } else if (op === 125 || op === 126 || op === 127) {
            need("storage");
            if (!space) fail(1);
            key(a);
            if (b < 0 || b >= 65536 || text || data.length > CHUNK) fail(2);
            if (op === 125) {
                begin(id, (signal) => transaction("readwrite", (s) => s.put(data, [a, b]), signal));
            } else if (op === 126) {
                begin(id, async (signal) => {
                    const v = await transaction(
                        "readonly",
                        (s, set) => {
                            const r = s.get([a, b]);
                            r.onsuccess = () => set(r.result);
                        },
                        signal,
                    );
                    if (!(v instanceof Uint8Array)) fail(5);
                    if (v.length > CHUNK) fail(3);
                    return { bytes: v };
                });
            } else {
                if (b !== 0) fail(2);
                begin(id, (signal) =>
                    transaction(
                        "readwrite",
                        (s) => s.delete(IDBKeyRange.bound([a, 0], [a, 65535])),
                        signal,
                    ),
                );
            }
        } else if (op === 129) {
            need("downloads");
            reserve(id);
            if (typeof showSaveFilePicker !== "function") fail(3);
            if (!navigator.userActivation?.isActive) fail(1);
            const name = policy.fileNames?.[id] || "download.bin";
            if (typeof name !== "string" || !/^[a-zA-Z0-9_. -]{1,100}$/.test(name)) fail(1);
            const s = { type: "save", controller: new AbortController(), busy: true };
            streams.set(id, s);
            try {
                begin(
                    id,
                    async (signal) => {
                        try {
                            if (!navigator.userActivation?.isActive) fail(1);
                            const file = await showSaveFilePicker({ suggestedName: name });
                            if (signal.aborted || s.controller.signal.aborted) fail(3);
                            s.writer = await file.createWritable();
                            if (signal.aborted || s.controller.signal.aborted) {
                                await s.writer.abort();
                                fail(3);
                            }
                            s.busy = false;
                            return { x: id };
                        } catch (e) {
                            if (streams.get(id) === s) streams.delete(id);
                            if (e?.name === "AbortError") fail(5);
                            if (e?.name === "SecurityError" || e?.name === "NotAllowedError")
                                fail(1);
                            throw e;
                        }
                    },
                    30000,
                );
            } catch (e) {
                streams.delete(id);
                throw e;
            }
        } else if (op === 130 || op === 131) {
            need("downloads");
            const s = stream(a, "save");
            if (text || data.length > CHUNK || (op === 131 && data.length)) fail(2);
            s.busy = true;
            try {
                begin(id, async (signal) => {
                    const abort = () => {
                        s.controller.abort();
                        s.writer.abort().catch(() => {});
                    };
                    signal.addEventListener("abort", abort, { once: true });
                    try {
                        if (op === 130) await s.writer.write(data);
                        else {
                            await s.writer.close();
                            if (streams.get(a) === s) streams.delete(a);
                        }
                    } catch (e) {
                        if (streams.get(a) === s) streams.delete(a);
                        await s.writer.abort().catch(() => {});
                        throw e;
                    } finally {
                        s.busy = false;
                        signal.removeEventListener("abort", abort);
                    }
                });
            } catch (e) {
                s.busy = false;
                throw e;
            }
        } else if (op >= 110 && op <= 114) {
            need("storage");
            if (!space) fail(1);
            if (op === 110) {
                key(a);
                if (![0, 1].includes(b)) fail(2);
                begin(id, async (signal) => {
                    const v = await transaction(
                        "readonly",
                        (s, set) => {
                            const r = s.get(a);
                            r.onsuccess = () => set(r.result);
                        },
                        signal,
                    );
                    if (v === undefined) fail(5);
                    if (!(v instanceof Uint8Array) || v.byteLength > LIMIT) fail(3);
                    return b ? { bytes: new Uint8Array(v) } : { text: dec.decode(v) };
                });
            } else if (op === 111) {
                key(a);
                if (![0, 1].includes(b) || (b === 0 && data.length) || (b === 1 && text.length))
                    fail(2);
                const value = b ? data : enc.encode(text);
                begin(id, (signal) => transaction("readwrite", (s) => s.put(value, a), signal));
            } else if (op === 112) {
                key(a);
                begin(id, (signal) => transaction("readwrite", (s) => s.delete(a), signal));
            } else if (op === 113) {
                begin(id, async (signal) => {
                    // Numeric pages exclude array-valued chunk keys. Keep one read snapshot.
                    const allowed = [];
                    await transaction(
                        "readonly",
                        (s) => {
                            const page = (lower, open) => {
                                const range = IDBKeyRange.bound(lower, MAX_ID, open);
                                const r = s.getAllKeys(range, 256);
                                r.onsuccess = () => {
                                    if (signal.aborted) return;
                                    for (const k of r.result) {
                                        if (space.keys.has(k) && allowed.push(k) > 4096) return;
                                    }
                                    const last = r.result.at(-1);
                                    if (r.result.length === 256 && last < MAX_ID) page(last, true);
                                };
                            };
                            page(0, false);
                        },
                        signal,
                    );
                    if (allowed.length > 4096) fail(4);
                    const out = new Uint8Array(allowed.length * 4),
                        view = new DataView(out.buffer);
                    allowed.forEach((k, i) => view.setInt32(i * 4, k, true));
                    return { bytes: out, x: allowed.length };
                });
            } else {
                if (text) fail(2);
                // Batch records: one byte operation (0 delete, 1 put), i32 key,
                // u32 byte length, then raw bytes. All records commit in one transaction.
                const view = new DataView(data.buffer, data.byteOffset, data.byteLength),
                    records = [];
                for (let p = 0; p < data.length; ) {
                    if (p + 9 > data.length) fail(2);
                    const action = data[p],
                        k = view.getInt32(p + 1, true),
                        n = view.getUint32(p + 5, true);
                    p += 9;
                    key(k);
                    if (action > 1 || (!action && n) || n > data.length - p) fail(2);
                    records.push([action, k, data.slice(p, p + n)]);
                    p += n;
                    if (records.length > 256) fail(4);
                }
                if (!records.length) fail(2);
                begin(id, (signal) =>
                    transaction(
                        "readwrite",
                        (s) => {
                            for (const [action, k, v] of records)
                                action ? s.put(v, k) : s.delete(k);
                        },
                        signal,
                    ),
                );
            }
        } else fail(2);
        return 0;
    }
    function close() {
        if (closed) return;
        closed = true;
        for (const t of tasks.values()) {
            clearTimeout(t.timer);
            t.controller.abort();
        }
        tasks.clear();
        for (const ws of sockets.values()) {
            clearTimeout(ws._mbTimer);
            ws.onopen = ws.onmessage = ws.onclose = ws.onerror = null;
            ws.close();
        }
        sockets.clear();
        for (const s of streams.values()) {
            s.controller.abort();
            s.reader?.cancel().catch(() => {});
            s.writer?.abort().catch(() => {});
        }
        streams.clear();
        files.clear();
        for (const url of urls) URL.revokeObjectURL(url);
        urls.clear();
        db?.close();
        db = null;
    }
    ctx.signal?.addEventListener("abort", close, { once: true });
    return {
        command,
        close,
        stats: () => ({ tasks: tasks.size, sockets: sockets.size, files: files.size }),
    };
}
