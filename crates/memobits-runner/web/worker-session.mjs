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
        if (turn.destination) {
            try {
                const source = checked(data.value);
                const dest = checked(turn.destination);
                if (source.kind !== dest.kind || source.bytes.length > dest.bytes.length) {
                    throw RangeError("Query destination too small");
                }
                dest.bytes.set(source.bytes);
                turn.resolve(source.bytes.length / source.Type.BYTES_PER_ELEMENT);
            } catch (error) { turn.reject(error); }
        } else turn.resolve(data.value);
    };
    function send(op, args, transfer = [], destination) {
        if (closed) return Promise.reject(Error("Session closed"));
        if (pending) return Promise.reject(Error("Session busy"));
        return new Promise((resolve, reject) => {
            const timer = setTimeout(() => stop(new DOMException("Worker deadline exceeded", "TimeoutError")), timeoutMs);
            pending = {op, timer, resolve, reject, destination};
            try { worker.postMessage({op, args}, transfer); }
            catch (error) { stop(error); }
        });
    }
    function call(op, ...args) { return send(op, args); }
    function typedCall(op, dest, name, args) {
        if (closed || pending) return call(op);
        try {
            const view = checked(dest);
            const limit = maxBytes ?? 256 * 1024 * 1024;
            const length = Math.min(view.bytes.length / view.Type.BYTES_PER_ELEMENT,
                Math.floor(limit / view.Type.BYTES_PER_ELEMENT));
            return send(op, op === "fillInto" ? [view.kind, length, name, ...args] :
                [view.kind, name, ...args], [], dest);
        } catch (error) { return Promise.reject(error); }
    }
    await call("open", bytes, {dispose, maxBytes});
    return Object.freeze({
        load: (name, value, ...args) => {
            if (closed || pending) return call("load");
            try {
                const {Type, bytes: source} = checked(value);
                if (source.length > (maxBytes ?? 256 * 1024 * 1024)) throw RangeError("State input exceeds payload limit");
                const copy = new Type(source.length / Type.BYTES_PER_ELEMENT);
                new Uint8Array(copy.buffer).set(source);
                return send("load", [name, copy, ...args], [copy.buffer]);
            } catch (error) { return Promise.reject(error); }
        },
        step: (...args) => call("step", ...args),
        queryInto: (dest, name, ...args) => typedCall("queryInto", dest, name, args),
        fillInto: (dest, name, ...args) => typedCall("fillInto", dest, name, args),
        start: (...args) => call("start", ...args),
        query: (...args) => call("query", ...args),
        update: (...args) => call("update", ...args),
        stats: () => call("stats"),
        close: () => closed ? Promise.resolve() : call("close"),
        terminate: abort,
    });
}

// Use intrinsic slots to reject shared, detached and out-of-bounds views.
const typed = Object.getPrototypeOf(Uint8Array.prototype);
const slot = key => Object.getOwnPropertyDescriptor(typed, key).get;
const nameOf = slot(Symbol.toStringTag), bufferOf = slot("buffer");
const offsetOf = slot("byteOffset"), sizeOf = slot("byteLength");
const privateLength = Object.getOwnPropertyDescriptor(ArrayBuffer.prototype, "byteLength").get;
const kinds = new Map([["Uint8Array", ["u8", Uint8Array]], ["Uint32Array", ["u32", Uint32Array]],
    ["Float64Array", ["f64", Float64Array]]]);
function checked(value) {
    const entry = kinds.get(nameOf.call(value));
    if (!entry) throw TypeError("Incompatible list");
    typed.values.call(value);
    const buffer = bufferOf.call(value);
    privateLength.call(buffer);
    return {kind:entry[0], Type:entry[1], bytes:new Uint8Array(buffer, offsetOf.call(value), sizeOf.call(value))};
}
