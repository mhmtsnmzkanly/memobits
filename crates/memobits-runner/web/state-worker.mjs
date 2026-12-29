// Dedicated worker for trusted, import-free state libraries.
import {openStateSession, workerFill, workerQuery} from "./list-session.mjs";

let session;
self.onmessage = async ({data: {op, args}}) => {
    try {
        let value, transfer = [];
        if (op === "open" && !session) {
            session = await openStateSession(...args);
        } else if (op === "load" && session) {
            session.load(...args);
        } else if (op === "queryInto" && session) {
            // Query returns a private, bounded copy. Never send caller storage.
            const [kind, name, ...scalars] = args;
            value = session[workerQuery](kind, name, ...scalars);
            transfer = [value.buffer];
        } else if (op === "fillInto" && session) {
            value = session[workerFill](...args);
            transfer = [value.buffer];
        } else if (["start", "step", "query", "update", "stats", "close"].includes(op) && session) {
            value = session[op](...args);
            if (ArrayBuffer.isView(value)) transfer = [value.buffer];
        } else {
            throw TypeError("Unknown state operation");
        }
        self.postMessage({ok: true, value}, transfer);
    } catch (error) {
        self.postMessage({ok: false, message: String(error)});
    }
};
