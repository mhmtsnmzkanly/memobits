// Persistent trusted application host. Worker mode keeps Wasm off the UI thread.
// Both modes use the same page-owned, policy-checked service broker.
import {createHost} from "./host.mjs";
import {createBrowserServices, eventState, guestCallbacks} from "./web-services-runtime.mjs";
export async function startWebApp(bytes, descriptor, root, policy, {worker = true, onResult, onError} = {}) {
    let closed = false, busy = false, scheduled = false, host, thread, state, commands;
    const queue = [];
    const broker = createBrowserServices(root, policy, event => enqueue(event));
    function close() {
        if (closed) return;
        closed = true; queue.length = 0;
        host?.close(); thread?.terminate(); broker.close();
    }
    function fail(error) { close(); onError?.(error); }
    function batch(list, result) {
        if (closed) return;
        if (!Array.isArray(list) || list.length > 128) { fail(Error("invalid batch")); return; }
        try {
            for (const command of list) broker.command(command);
            busy = false;
            onResult?.(result);
            schedule();
        } catch (error) { fail(error); }
    }
    function schedule() {
        if (closed || scheduled) return;
        scheduled = true;
        setTimeout(() => { scheduled = false; pump(); }, 0);
    }
    function enqueue(event) {
        if (closed) return;
        if (queue.length >= 128) { fail(Error("event queue full")); return; }
        queue.push(event); schedule();
    }
    function pump() {
        if (closed || busy || !queue.length) return;
        busy = true;
        const event = queue.shift();
        if (thread) thread.postMessage({type: "event", event});
        else {
            try {
                state = Object.assign(state, eventState(event));
                commands = [];
                const result = host.call("main");
                // Defer application of commands so event delivery never reenters Wasm.
                queueMicrotask(() => batch(commands, result));
            } catch (error) { fail(error); }
        }
    }
    try {
        if (worker) {
            thread = new Worker(new URL("./web-services-worker.mjs", import.meta.url), {type: "module"});
            await new Promise((resolve, reject) => {
                thread.onerror = error => { reject(error); fail(error); };
                thread.onmessageerror = () => { const error = Error("invalid worker message"); reject(error); fail(error); };
                thread.onmessage = ({data}) => {
                    if (!data || typeof data !== "object") { const error = Error("invalid worker message"); reject(error); fail(error); return; }
                    if (data.type === "ready") resolve();
                    else if (data.type === "batch" && busy && Number.isInteger(data.result)) batch(data.commands, data.result);
                    else if (data.type === "error") {
                        const error = Error(data.error); reject(error); fail(error);
                    } else { const error = Error("invalid worker message"); reject(error); fail(error); }
                };
                thread.postMessage({type: "init", bytes, descriptor});
            });
        } else {
            state = eventState();
            host = await createHost(bytes, descriptor, {
                allow: ["custom"], custom: guestCallbacks(state, command => commands.push(command)),
            });
        }
        enqueue({kind: 0, id: 0, status: 0, text: ""});
        return {close, stats: () => broker.stats()};
    } catch (error) { close(); throw error; }
}
