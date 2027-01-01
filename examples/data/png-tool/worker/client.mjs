export function convert(operation, input, {signal, started} = {}) {
    return new Promise((resolve, reject) => {
        if (signal?.aborted) return reject(signal.reason);
        if (!(input instanceof Uint8Array) || input.length > 2097152 ||
            (operation !== "encode" && operation !== "decode")) throw Error("invalid request");
        const copy = new Uint8Array(input);
        const worker = new Worker(new URL("./codec.mjs", import.meta.url), {type: "module"});
        const finish = (callback, value) => {
            clearTimeout(timer);
            signal?.removeEventListener("abort", abort);
            worker.terminate();
            callback(value);
        };
        const abort = () => finish(reject, signal.reason);
        const timer = setTimeout(() => finish(reject, Error("codec timed out")), 10000);
        signal?.addEventListener("abort", abort, {once: true});
        worker.onerror = e => finish(reject, Error(e.message));
        worker.onmessage = ({data}) => {
            if (data.started) {
                try { started?.(); } catch (error) { finish(reject, error); }
            } else if (data.output instanceof Uint8Array) {
                finish(resolve, data.output);
            } else {
                finish(reject, Error(data.error || "invalid response"));
            }
        };
        worker.postMessage({operation, input: copy}, [copy.buffer]);
    });
}
