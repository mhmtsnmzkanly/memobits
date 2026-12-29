// Dedicated worker for trusted, import-free state libraries.
import {openStateSession} from "./list-session.mjs";

let session, signatures;
const types = {u8: Uint8Array, u32: Uint32Array, f64: Float64Array};
self.onmessage = async ({data: {op, args}}) => {
    try {
        let value, transfer = [];
        if (op === "open" && !session) {
            session = await openStateSession(...args);
            const module = await WebAssembly.compile(args[0]);
            const sections = WebAssembly.Module.customSections(module, "memobits.package.interface");
            const privateSections = WebAssembly.Module.customSections(module, "memobits.session.interface");
            const iface = JSON.parse(new TextDecoder().decode(sections[0] ?? privateSections[0]));
            signatures = new Map(iface.exports.map(entry => [entry.alias, entry.signature]));
        } else if (op === "load" && session) {
            session.load(...args);
        } else if (op === "queryInto" && session) {
            // Query returns a private, bounded copy. Never send caller storage.
            const [kind, name, ...scalars] = args;
            value = session.query(name, ...scalars);
            if (!ArrayBuffer.isView(value) || value.constructor !== types[kind]) {
                throw TypeError("Incompatible query destination");
            }
            transfer = [value.buffer];
        } else if (op === "fillInto" && session) {
            const [kind, length, name, ...scalars] = args;
            const Type = types[kind];
            if (!Type || !Number.isSafeInteger(length) || length < 0) throw TypeError("Invalid projection");
            const array = signatures.get(name)?.parameters?.at(-1)?.ty?.array;
            if (!array || !Number.isSafeInteger(array.length) || array.length < 1 ||
                array.length > length || array.element !== kind) throw RangeError("Invalid projection capacity");
            const dest = new Type(array.length);
            const count = session.fillInto(dest, name, ...scalars);
            value = dest.slice(0, count);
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
