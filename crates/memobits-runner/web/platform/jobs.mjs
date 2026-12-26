// Page-owned pool of short-lived, command-free Wasm jobs.
export function createJobPool(entries, {parallel = 2, queued = 8, timeoutMs = 2000} = {}) {
    if (![parallel,queued,timeoutMs].every(Number.isInteger) || parallel < 1 || parallel > 4 ||
        queued < 0 || queued > 16 || timeoutMs < 10 || timeoutMs > 10000) throw RangeError("job limits");
    const jobs = new Map(Object.entries(entries).map(([id,entry]) =>
        [id,{bytes:new Uint8Array(entry.bytes).slice(),descriptor:structuredClone(entry.descriptor)}]));
    const active = new Set(), waiting = [];
    let closed = false;
    function pump() {
        while (!closed && active.size < parallel && waiting.length) {
            const task = waiting.shift();
            task.signal?.removeEventListener("abort",task.cancelWaiting);
            if (task.signal?.aborted) { task.reject(3); continue; }
            const worker = new Worker(new URL("./job-worker.mjs",import.meta.url),{type:"module"});
            active.add(task);
            let timer;
            const finish = (error,value) => {
                if (!active.delete(task)) return;
                clearTimeout(timer); worker.terminate();
                task.signal?.removeEventListener("abort",abort);
                if (error) task.reject(error); else task.resolve(value);
                pump();
            };
            const abort = () => finish(3);
            task.cancel = abort;
            task.signal?.addEventListener("abort",abort,{once:true});
            timer = setTimeout(abort,timeoutMs);
            worker.onerror = abort;
            worker.onmessageerror = abort;
            worker.onmessage = ({data}) => Number.isInteger(data?.result) ?
                finish(null,String(data.result)) : finish(3);
            const entry = jobs.get(String(task.id));
            worker.postMessage({bytes:entry.bytes,descriptor:entry.descriptor,text:task.text});
        }
    }
    return {
        runJob(id,text,signal) {
            if (closed || !jobs.has(String(id))) return Promise.reject(1);
            if (typeof text !== "string" || new TextEncoder().encode(text).length > 4096) return Promise.reject(2);
            if (active.size >= parallel && waiting.length >= queued) return Promise.reject(4);
            return new Promise((resolve,reject) => {
                const task = {id,text,signal,resolve,reject};
                task.cancelWaiting = () => {
                    const i = waiting.indexOf(task);
                    if (i >= 0) { waiting.splice(i,1); reject(3); }
                };
                if (signal?.aborted) { reject(3); return; }
                signal?.addEventListener("abort",task.cancelWaiting,{once:true});
                waiting.push(task); pump();
            });
        },
        close() {
            if (closed) return;
            closed = true;
            for (const task of waiting.splice(0)) {
                task.signal?.removeEventListener("abort",task.cancelWaiting); task.reject(3);
            }
            for (const task of [...active]) task.cancel?.();
        }
    };
}
