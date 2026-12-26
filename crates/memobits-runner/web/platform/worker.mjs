import { createTransport } from "./transport.mjs";
let transport,
    busy = false;
self.onmessage = async ({ data }) => {
    try {
        if (data?.type === "init" && !transport && !busy) {
            busy = true;
            transport = await createTransport(data.bytes, data.descriptor, data.limits);
            busy = false;
            self.postMessage({ type: "ready" });
        } else if (data?.type === "step" && transport && !busy) {
            busy = true;
            const batch = transport.step(data.event);
            busy = false;
            self.postMessage({ type: "batch", ...batch });
        } else throw Error("invalid worker request");
    } catch (error) {
        transport?.close();
        transport = null;
        self.onmessage = null;
        self.postMessage({ type: "error", error: String(error.message ?? error).slice(0, 1024) });
    }
};
