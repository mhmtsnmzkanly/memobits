import { createBroker } from "./broker.mjs";
import { createTransport, inspectV2, validEvent, MAX_BYTES, MAX_COMMANDS, MAX_TURN_BYTES, budget } from "./transport.mjs";

// A Worker is retained across turns so guest-owned state survives. Each turn has
// a deadline, and a failed session is permanently closed.
export async function start(
    bytes,
    descriptor,
    root,
    policy,
    { worker = true, timeoutMs = 2000, signal, onResult, onError, hostServices = {} } = {},
) {
    if (!Number.isSafeInteger(timeoutMs) || timeoutMs < 1 || timeoutMs > 2147483647)
        throw RangeError("invalid timeout");
    const view =
        bytes instanceof ArrayBuffer
            ? new Uint8Array(bytes)
            : ArrayBuffer.isView(bytes)
              ? new Uint8Array(bytes.buffer, bytes.byteOffset, bytes.byteLength)
              : null;
    const limits = structuredClone(policy?.limits ?? {});
    const moduleBytes = budget(limits.moduleBytes, 4 * MAX_BYTES, 16 * MAX_BYTES);
    const queueBytes = budget(limits.queueBytes, 4 * MAX_BYTES, 16 * MAX_BYTES);
    const queueEvents = budget(limits.queueEvents, 128, 512);
    if (!view || view.byteLength > moduleBytes) throw Error("module budget exceeded");
    const copy = view.slice().buffer;
    const turnBytes = budget(limits.turnBytes, MAX_TURN_BYTES, 4 * MAX_TURN_BYTES);
    inspectV2(copy, descriptor, limits);
    let closed = false,
        busy = false,
        scheduled = false,
        thread,
        transport,
        timer,
        broker;
    let readyResolve,
        readyReject,
        turns = 0,
        queuedBytes = 0;
    const abort = () => fail(Error("execution cancelled"));
    if (signal?.aborted) throw Error("execution cancelled");
    signal?.addEventListener("abort", abort, { once: true });
    const queue = [];
    function close() {
        if (closed) return;
        closed = true;
        clearTimeout(timer);
        queue.length = 0;
        queuedBytes = 0;
        signal?.removeEventListener("abort", abort);
        thread?.terminate();
        transport?.close();
        broker?.close();
        readyReject?.(Error("session closed"));
    }
    function fail(error) {
        if (closed) return;
        readyReject?.(error);
        close();
        onError?.(error);
    }
    function deadline() {
        clearTimeout(timer);
        timer = setTimeout(() => fail(Error("execution timed out")), timeoutMs);
    }
    function schedule() {
        if (closed || scheduled) return;
        scheduled = true;
        setTimeout(() => {
            scheduled = false;
            pump();
        }, 0);
    }
    function enqueue(event) {
        if (closed) return;
        if (!validEvent(event)) {
            fail(Error("invalid event"));
            return;
        }
        const size = event.bytes?.length ?? new TextEncoder().encode(event.text ?? "").length;
        if (queuedBytes + size > queueBytes) {
            fail(Error("event byte queue full"));
            return;
        }
        if (queue.length >= queueEvents) {
            fail(Error("event queue full"));
            return;
        }
        queuedBytes += size;
        // Only the broker supplies binary events. It hands off a private snapshot.
        queue.push(event);
        schedule();
    }
    function batch(commands, result) {
        if (closed) return;
        try {
            if (
                !busy ||
                !Array.isArray(commands) ||
                commands.length > MAX_COMMANDS ||
                !Number.isInteger(result) ||
                result < -2147483648 ||
                result > 2147483647
            )
                throw Error("invalid batch");
            let size = 0;
            for (const c of commands) {
                const int = (n) => Number.isInteger(n) && n >= -2147483648 && n <= 2147483647;
                if (
                    !c ||
                    !int(c.op) ||
                    !Array.isArray(c.args) ||
                    c.args.length !== 6 ||
                    !c.args.every(int) ||
                    typeof c.text !== "string" ||
                    !(c.bytes instanceof Uint8Array) ||
                    (c.bytes.length && c.text)
                )
                    throw Error("invalid command");
                const payload = c.bytes.length + new TextEncoder().encode(c.text).length;
                if (payload > MAX_BYTES) throw Error("command byte budget exceeded");
                size += payload;
                if (size > turnBytes) throw Error("turn byte budget exceeded");
            }
            clearTimeout(timer);
            for (const c of commands) {
                broker.command(c);
                if (closed) return;
            }
            busy = false;
            turns++;
            onResult?.(result);
            schedule();
        } catch (error) {
            fail(error);
        }
    }
    function pump() {
        if (closed || busy || !queue.length) return;
        busy = true;
        deadline();
        const event = queue.shift();
        queuedBytes -= event.bytes?.length ?? new TextEncoder().encode(event.text ?? "").length;
        try {
            if (thread) {
                const message = { type: "step", event };
                if (event.bytes?.length) thread.postMessage(message, [event.bytes.buffer]);
                else thread.postMessage(message);
            } else {
                const result = transport.step(event);
                queueMicrotask(() => batch(result.commands, result.result));
            }
        } catch (error) {
            fail(error);
        }
    }
    try {
        broker = createBroker(root, policy, enqueue, hostServices);
        if (worker) {
            thread = new Worker(new URL("./worker.mjs", import.meta.url), { type: "module" });
            await new Promise((resolve, reject) => {
                readyResolve = resolve;
                readyReject = reject;
                deadline();
                thread.onerror = () => fail(Error("worker failed"));
                thread.onmessageerror = () => fail(Error("invalid worker message"));
                thread.onmessage = ({ data }) => {
                    if (data?.type === "ready" && readyResolve) {
                        clearTimeout(timer);
                        readyResolve();
                        readyResolve = null;
                        readyReject = null;
                    } else if (data?.type === "batch") batch(data.commands, data.result);
                    else if (data?.type === "error") fail(Error(String(data.error).slice(0, 1024)));
                    else fail(Error("invalid worker message"));
                };
                thread.postMessage({ type: "init", bytes: copy, descriptor, limits }, [copy]);
            });
        } else {
            // Trusted mode cannot interrupt synchronous Wasm. Use a Worker for untrusted code.
            transport = await createTransport(copy, descriptor, limits);
            if (closed) transport.close();
        }
        enqueue({ kind: 0, id: 0, status: 0, text: "" });
        if (closed) throw Error("session closed");
        return { close, stats: () => ({ ...broker.stats(), turns, queued: queue.length, closed }) };
    } catch (error) {
        close();
        throw error;
    }
}
