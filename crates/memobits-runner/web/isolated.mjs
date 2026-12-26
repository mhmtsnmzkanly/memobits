// One fresh worker per invocation. No guest memory or callbacks cross the boundary.
export function runIsolated(bytes, descriptor, {
    allow = [], signal, timeoutMs = 2000, moduleBytes = 4 * 1024 * 1024,
    memoryPages = 256, outputBytes = 65536,
} = {}) {
    for (const [name, value] of Object.entries({timeoutMs, moduleBytes, memoryPages, outputBytes})) {
        if (!Number.isSafeInteger(value) || value < 0) throw RangeError('invalid ' + name);
    }
    if (!timeoutMs || timeoutMs > 2147483647 || memoryPages > 65536) throw RangeError("invalid limits");
    const view = bytes instanceof ArrayBuffer ? new Uint8Array(bytes) :
        ArrayBuffer.isView(bytes) ? new Uint8Array(bytes.buffer, bytes.byteOffset, bytes.byteLength) : null;
    if (!view || view.byteLength > moduleBytes) return Promise.reject(Error("module budget exceeded"));
    const copy = view.slice().buffer;
    return new Promise((resolve, reject) => {
        if (signal?.aborted) { reject(Error("execution cancelled")); return; }
        const worker = new Worker(new URL("./isolated-worker.mjs", import.meta.url), {type: "module"});
        let done = false, output = "", received = 0;
        const encoder = new TextEncoder();
        const finish = (error, result) => {
            if (done) return;
            done = true;
            clearTimeout(timer);
            signal?.removeEventListener("abort", abort);
            worker.terminate();
            if (error) reject(error); else resolve({result, output});
        };
        const abort = () => finish(Error("execution cancelled"));
        const timer = setTimeout(() => finish(Error("execution timed out")), timeoutMs);
        signal?.addEventListener("abort", abort, {once: true});
        worker.onerror = () => finish(Error("worker failed"));
        worker.onmessageerror = () => finish(Error("invalid worker message"));
        worker.onmessage = ({data}) => {
            if (data?.type === "output" && typeof data.text === "string") {
                received += encoder.encode(data.text).byteLength;
                if (received > outputBytes) finish(Error("output budget exceeded"));
                else output += data.text;
            } else if (data?.type === "result" && Number.isInteger(data.result) &&
                data.result >= -2147483648 && data.result <= 2147483647) finish(null, data.result);
            else if (data?.type === "error" && typeof data.error === "string" && data.error.length <= 1024)
                finish(Error(data.error));
            else finish(Error("invalid worker message"));
        };
        try {
            worker.postMessage({type: "run", bytes: copy, descriptor, allow,
                limits: {moduleBytes, memoryPages, outputBytes}}, [copy]);
        } catch (error) { finish(error); }
    });
}
