// Trusted state sessions only. Protocol decoding and host work belong to
// the application. The group schedules scalar calls and retires replies.
import {openStateSession} from "./list-session.mjs";
import {openWorkerSession} from "./worker-session.mjs";

function positive(value, limit, name) {
    if (!Number.isSafeInteger(value) || value < 1 || value > limit) {
        throw RangeError("Invalid " + name);
    }
}

export function createTaskGroup(bytes, {
    worker = false, maxRoots = 8, turnsPerTick = 4, maxPolls = 1024,
    timeoutMs = 5000, requestTimeoutMs = 30000, onRequest,
} = {}) {
    positive(maxRoots, 64, "root limit");
    positive(turnsPerTick, 64, "turn limit");
    positive(maxPolls, 0xffffffff, "poll limit");
    positive(timeoutMs, 2147483647, "Worker deadline");
    positive(requestTimeoutMs, 2147483647, "request deadline");
    if (typeof worker !== "boolean" || typeof onRequest !== "function") {
        throw TypeError("Expected worker flag and request handler");
    }
    if (!(bytes instanceof Uint8Array)) throw TypeError("Expected Uint8Array");
    const moduleBytes = new Uint8Array(bytes);
    const roots = new Map();
    const ready = new Map();
    let sequence = 0, timer, closing;

    function tick() {
        timer = undefined;
        // Resumed continuations run as microtasks after this batch. A root
        // that yields must rejoin at the back on a later browser turn.
        let n = 0;
        for (const [id, resume] of ready) {
            ready.delete(id);
            resume();
            if (++n === turnsPerTick) break;
        }
        if (ready.size) timer = setTimeout(tick, 0);
    }

    function start({start, poll, dispose, decode}, ...args) {
        if (closing) throw Error("Task group closed");
        if (roots.size >= maxRoots) throw RangeError("Task group full");
        if (![start, poll, dispose].every(name => typeof name === "string" && name.length)
            || typeof decode !== "function" || !args.every(Number.isFinite)) {
            throw TypeError("Invalid task protocol or arguments");
        }
        positive(sequence + 1, Number.MAX_SAFE_INTEGER, "root ID");
        const id = ++sequence;
        const controller = new AbortController();
        const {signal} = controller;
        let pending, finished = false, busy = false;

        function cancel() {
            if (finished || signal.aborted) return false;
            controller.abort();
            ready.get(id)?.();
            ready.delete(id);
            if (!ready.size) {
                clearTimeout(timer);
                timer = undefined;
            }
            pending?.(signal.reason);
            return true;
        }

        function request(value) {
            return new Promise((resolve, reject) => {
                const work = new AbortController();
                const deadline = setTimeout(() => retire(new DOMException(
                    "Task request expired", "TimeoutError")), requestTimeoutMs);
                function retire(error, result) {
                    if (pending !== retire) return false;
                    pending = undefined;
                    clearTimeout(deadline);
                    work.abort();
                    if (error) reject(error);
                    else resolve(result);
                    return true;
                }
                pending = retire;
                function reply(result) {
                    if (!Number.isInteger(result) || result < 0 || result > 0xffffffff) return false;
                    return retire(null, result);
                }
                const fail = error => retire(error || Error("Task request failed"));
                try {
                    Promise.resolve(onRequest({id, value, reply, signal: work.signal})).catch(fail);
                } catch (error) { fail(error); }
            });
        }

        async function run() {
            let app;
            try {
                // Abort a Worker only during an in-flight operation. An
                // idle owner can run its consuming disposer normally.
                const interrupt = new AbortController();
                signal.addEventListener("abort", () => {
                    if (busy) interrupt.abort();
                }, {once: true});
                busy = true;
                const open = worker ? openWorkerSession : openStateSession;
                app = await open(moduleBytes, {dispose, timeoutMs, signal: interrupt.signal});
                signal.throwIfAborted();
                await app.start(start, ...args);
                busy = false;
                let ticket = 0, reply = 0;
                for (let count = 0; count < maxPolls; count++) {
                    signal.throwIfAborted();
                    await new Promise(resolve => {
                        ready.set(id, resolve);
                        if (timer === undefined) timer = setTimeout(tick, 0);
                    });
                    signal.throwIfAborted();
                    busy = true;
                    const code = await app.update(poll, ticket, reply);
                    busy = false;
                    signal.throwIfAborted();
                    // Decoders are application callbacks. Even a property
                    // getter may cancel the root or return a different value
                    // on a second read. Snapshot once before admitting work.
                    const {kind, ticket: nextTicket, value} = decode(code);
                    signal.throwIfAborted();
                    if (kind === "done" && Number.isFinite(value)) return value;
                    if (count + 1 === maxPolls) throw RangeError("Task poll limit");
                    if (kind === "yield") {
                        ticket = reply = 0;
                    } else if (kind === "request" && Number.isFinite(value)) {
                        positive(nextTicket, 0xffffffff, "ticket");
                        ticket = nextTicket;
                        reply = await request(value);
                    } else {
                        throw TypeError("Invalid task step");
                    }
                }
            } catch (error) {
                signal.throwIfAborted();
                throw error;
            } finally {
                finished = true;
                try { await app?.close(); }
                finally { roots.delete(id); }
            }
        }

        const handle = Object.freeze({id, cancel, result: run()});
        roots.set(id, handle);
        return handle;
    }

    function close() {
        if (!closing) {
            const active = [...roots.values()];
            closing = Promise.allSettled(active.map(root => root.result));
            for (const root of active) root.cancel();
        }
        return closing;
    }
    return Object.freeze({start, close, get size() { return roots.size; }});
}
