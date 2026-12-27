// Trusted state modules only. The caller never runs guest code or holds
// guest memory. A failed turn invalidates the entire instance.
export async function openWorkerSession(bytes, {dispose, maxBytes, timeoutMs = 5000, signal} = {}) {
    if (!Number.isSafeInteger(timeoutMs) || timeoutMs < 1 || timeoutMs > 2147483647) {
        throw RangeError("Invalid worker deadline");
    }
    if (signal !== undefined && !(signal instanceof AbortSignal)) throw TypeError("Invalid signal");
    signal?.throwIfAborted();
    const worker = new Worker(new URL("./state-worker.mjs", import.meta.url), {type: "module"});
    let pending, closed = false;
    function abort() { stop(new DOMException("Session aborted", "AbortError")); }
    function stop(error) {
        if (closed) return;
        closed = true;
        signal?.removeEventListener("abort", abort);
        worker.terminate();
        if (pending) {
            clearTimeout(pending.timer);
            pending.reject(error);
            pending = undefined;
        }
    }
    signal?.addEventListener("abort", abort, {once: true});
    worker.onerror = event => stop(Error(event.message));
    worker.onmessageerror = () => stop(Error("Invalid worker reply"));
    worker.onmessage = ({data}) => {
        if (!pending || data?.ok !== true) return stop(Error(data?.message ?? "Invalid worker reply"));
        const turn = pending;
        clearTimeout(turn.timer);
        pending = undefined;
        if (turn.op === "close") stop();
        turn.resolve(data.value);
    };
    function call(op, ...args) {
        if (closed) return Promise.reject(Error("Session closed"));
        if (pending) return Promise.reject(Error("Session busy"));
        return new Promise((resolve, reject) => {
            const timer = setTimeout(() => stop(new DOMException("Worker deadline exceeded", "TimeoutError")), timeoutMs);
            pending = {op, timer, resolve, reject};
            try { worker.postMessage({op, args}); }
            catch (error) { stop(error); }
        });
    }
    await call("open", bytes, {dispose, maxBytes});
    return Object.freeze({
        start: (...args) => call("start", ...args),
        query: (...args) => call("query", ...args),
        update: (...args) => call("update", ...args),
        stats: () => call("stats"),
        close: () => closed ? Promise.resolve() : call("close"),
        terminate: abort,
    });
}
