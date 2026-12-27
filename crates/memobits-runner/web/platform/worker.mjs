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
            // Each finished binary command owns its exact buffer. The transport
            // has released the turn, so nothing on this side needs it again.
            const transfers = [];
            for (const { bytes } of batch.commands)
                if (bytes.length) transfers.push(bytes.buffer);
            const message = { type: "batch", ...batch };
            if (transfers.length) self.postMessage(message, transfers);
            else self.postMessage(message);
        } else throw Error("invalid worker request");
    } catch (error) {
        transport?.close();
        transport = null;
        self.onmessage = null;
        self.postMessage({ type: "error", error: String(error.message ?? error).slice(0, 1024) });
    }
};
