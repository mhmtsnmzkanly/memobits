// This module is only an entry point for a dedicated module Worker.
import {openStateSession} from "./list-session.mjs";

let session;
self.onmessage = async ({data: {op, args}}) => {
    try {
        let value;
        if (op === "open" && !session) {
            session = await openStateSession(...args);
        } else if (["start", "query", "update", "stats", "close"].includes(op)) {
            value = session[op](...args);
        } else {
            throw TypeError("Unknown state operation");
        }
        self.postMessage({ok: true, value});
    } catch (error) {
        self.postMessage({ok: false, message: String(error)});
    }
};
