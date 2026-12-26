import {createHost} from "./host.mjs";
import {inspectAbi} from "./isolated-abi.mjs";
import {inspectMemory} from "./isolated-limits.mjs";

self.onmessage = async ({data}) => {
    self.onmessage = null;
    let host;
    try {
        if (!data || data.type !== "run") throw Error("invalid request");
        const {bytes, descriptor, limits, allow} = data;
        if (!(bytes instanceof ArrayBuffer) || bytes.byteLength > limits.moduleBytes)
            throw Error("module budget exceeded");
        inspectMemory(bytes, limits.memoryPages);
        inspectAbi(bytes);
        let outputBytes = 0, pending = "";
        function flush() {
            if (pending) self.postMessage({type: "output", text: pending});
            pending = "";
        }
        const encoder = new TextEncoder();
        host = await createHost(bytes, descriptor, {
            allow,
            write(text) {
                outputBytes += encoder.encode(text).byteLength;
                if (outputBytes > limits.outputBytes) throw Error("output budget exceeded");
                pending += text;
                if (pending.length >= 4096) flush();
            },
        });
        const result = host.call("main");
        if (!Number.isInteger(result) || result < -2147483648 || result > 2147483647)
            throw Error("main must return i32");
        flush();
        self.postMessage({type: "result", result});
    } catch (error) {
        self.postMessage({type: "error", error: String(error.message ?? error).slice(0, 1024)});
    } finally {
        host?.close();
    }
};
