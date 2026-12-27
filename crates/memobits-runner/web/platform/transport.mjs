import { createHost } from "./host.mjs";
import { inspectMemory } from "./isolated-limits.mjs";

const wireSignatures = {
    wire_begin: [8, 0],
    wire_push: [2, 0],
    wire_finish: [0, 0],
    wire_kind: [0, 1],
    wire_id: [0, 1],
    wire_status: [0, 1],
    wire_x: [0, 1],
    wire_y: [0, 1],
    wire_len: [0, 1],
    wire_byte: [1, 1],
    wire_word: [1, 1],
    wire_forward: [2, 0],
    wire_mode: [0, 1],
};
export const MAX_BYTES = 1024 * 1024;
export const MAX_COMMANDS = 128;
export const MAX_TURN_BYTES = 1024 * 1024;

// Validate the small scalar ABI exposed by the isolated host.
function inspectAbi(bytes) {
    const data = new Uint8Array(bytes);
    let p = 8;
    function byte(end) {
        if (p >= end) throw Error("truncated Wasm ABI");
        return data[p++];
    }
    function uint(end) {
        let n = 0;
        for (let i = 0; i < 5; i++) {
            const b = byte(end);
            if (i === 4 && b > 15) throw Error("invalid Wasm integer");
            n += (b & 127) * 2 ** (7 * i);
            if (!(b & 128)) return n;
        }
        throw Error("invalid Wasm integer");
    }
    function count(end, limit) {
        const n = uint(end);
        if (n > limit || n > end - p) throw Error("Wasm ABI count exceeded");
        return n;
    }
    const decoder = new TextDecoder("utf-8", { fatal: true, ignoreBOM: true });
    function name(end) {
        const n = uint(end);
        if (n > end - p) throw Error("invalid Wasm name");
        const s = decoder.decode(data.subarray(p, p + n));
        p += n;
        return s;
    }
    function types(end, limit) {
        const n = count(end, limit),
            values = [];
        for (let i = 0; i < n; i++) {
            const t = byte(end);
            if (![0x7f, 0x7e, 0x7d, 0x7c].includes(t)) throw Error("non-scalar type unsupported");
            values.push(t);
        }
        return values;
    }
    const signatures = [],
        functions = [];
    const expected = new Map(
        Object.entries(wireSignatures).map(([name, sig]) => [
            "memobits:custom." + name,
            [Array(sig[0]).fill(0x7f), Array(sig[1]).fill(0x7f)],
        ]),
    );
    const matches = (sig, target) =>
        sig && target && sig[0].join() === target[0].join() && sig[1].join() === target[1].join();
    let main;
    while (p < data.length) {
        const id = byte(data.length),
            length = uint(data.length),
            end = p + length;
        if (end > data.length) throw Error("truncated Wasm section");
        if (id === 8) throw Error("Wasm start unsupported");
        if (id === 1) {
            const n = count(end, 65536);
            for (let i = 0; i < n; i++) {
                if (byte(end) !== 0x60) throw Error("non-function type unsupported");
                signatures.push([types(end, 16), types(end, 1)]);
            }
        } else if (id === 2) {
            const n = count(end, 65536);
            for (let i = 0; i < n; i++) {
                const key = name(end) + "." + name(end);
                if (byte(end) !== 0) throw Error("non-function imports unsupported");
                const index = uint(end);
                if (!expected.has(key)) throw Error("unsupported import " + key);
                if (!matches(signatures[index], expected.get(key)))
                    throw Error("invalid import signature " + key);
                functions.push(index);
            }
        } else if (id === 3) {
            const n = count(end, 65536);
            for (let i = 0; i < n; i++) functions.push(uint(end));
        } else if (id === 7) {
            const n = count(end, 65536);
            for (let i = 0; i < n; i++) {
                const key = name(end),
                    kind = byte(end),
                    index = uint(end);
                if (key === "main") {
                    if (kind !== 0) throw Error("invalid main signature");
                    main = index;
                }
            }
        } else {
            p = end;
            continue;
        }
        if (p !== end) throw Error("invalid Wasm ABI section");
    }
    if (main === undefined || !matches(signatures[functions[main]], [[], [0x7f]]))
        throw Error("invalid main signature");
}

export function inspectV2(bytes, descriptor, limits = {}) {
    if (
        !descriptor ||
        !Array.isArray(descriptor.required) ||
        descriptor.required.length !== 1 ||
        descriptor.required[0] !== "custom" ||
        !Array.isArray(descriptor.optional) ||
        descriptor.optional.length ||
        !/^[a-f0-9]{64}$/.test(descriptor.sha256)
    )
        throw Error("invalid web descriptor");
    if (bytes.byteLength > budget(limits.moduleBytes, 4 * MAX_BYTES, 16 * MAX_BYTES)) throw Error("module budget exceeded");
    inspectMemory(bytes, budget(limits.memoryPages, 256, 1024));
    inspectAbi(bytes);
}

export function validEvent(e) {
    const int = (n) => Number.isInteger(n) && n >= -2147483648 && n <= 2147483647;
    return (
        e &&
        [e.kind, e.id, e.status, e.x ?? 0, e.y ?? 0].every(int) &&
        (e.text === undefined || typeof e.text === "string") &&
        (e.bytes === undefined || e.bytes instanceof Uint8Array) &&
        !(e.bytes !== undefined && e.text) &&
        (e.bytes?.length ?? new TextEncoder().encode(e.text ?? "").length) <= MAX_BYTES
    );
}

export function budget(value, fallback, ceiling) {
    if (value === undefined) return fallback;
    if (!Number.isSafeInteger(value) || value < 1 || value > ceiling) throw RangeError("invalid budget");
    return value;
}
export async function createTransport(bytes, descriptor, limits = {}) {
    inspectV2(bytes, descriptor, limits);
    const turnBytes = budget(limits.turnBytes, MAX_TURN_BYTES, 4 * MAX_TURN_BYTES);
    let input = new Uint8Array(),
        mode = 0,
        pending = null,
        scratch = null,
        commands = [],
        total = 0,
        active = false;
    const decoder = new TextDecoder("utf-8", { fatal: true, ignoreBOM: true });
    const int = (n) => Number.isInteger(n) && n >= -2147483648 && n <= 2147483647;
    function reserve(count, pushing) {
        if (total + count > turnBytes) throw Error("turn byte budget exceeded");
        const needed = pending.size + count;
        if (needed > MAX_BYTES) throw Error("command byte budget exceeded");
        if (pushing && !pending.data) {
            // Reuse one small staging area per turn. First forwards stay exact.
            scratch ??= new Uint8Array(Math.min(256, turnBytes - total));
            pending.data = scratch;
        } else if (!pending.data || needed > pending.data.length) {
            const limit = Math.min(MAX_BYTES, turnBytes - total + pending.size);
            const capacity = Math.max(needed, pending.data ? pending.data.length * 2 : 0);
            const data = new Uint8Array(Math.min(limit, capacity));
            if (pending.data) data.set(pending.data.subarray(0, pending.size));
            pending.data = data;
        }
        total += count;
    }
    const custom = {
        wire_begin(op, a, b, c, d, e, f, m) {
            if (!active || pending || ![op, a, b, c, d, e, f].every(int) || ![0, 1].includes(m))
                throw Error("invalid begin");
            pending = { op, args: [a, b, c, d, e, f], mode: m, data: null, size: 0 };
        },
        wire_push(word, count) {
            if (
                !active ||
                !pending ||
                !Number.isInteger(count) ||
                count < 1 ||
                count > 3 ||
                !Number.isInteger(word) ||
                word < 0 ||
                word >= (1 << (8 * count))
            )
                throw Error("invalid word");
            reserve(count, true);
            const { data, size } = pending;
            // Uint8Array stores the low byte of each shifted word.
            data[size] = word;
            if (count >= 2) data[size + 1] = word >>> 8;
            if (count === 3) data[size + 2] = word >>> 16;
            pending.size += count;
        },
        wire_forward(offset, count) {
            if (!active || !pending || pending.mode !== mode || !int(offset) || !int(count) ||
                offset < 0 || count < 0 || offset > input.length || count > input.length - offset)
                throw Error("invalid forward");
            if (!count) return;
            reserve(count, false);
            pending.data.set(input.subarray(offset, offset + count), pending.size);
            pending.size += count;
        },
        wire_finish() {
            if (!active || !pending || commands.length >= MAX_COMMANDS)
                throw Error("command budget exceeded");
            const { data, size } = pending;
            // Even a completely filled scratch buffer must stay private to this turn.
            const owned = data !== scratch && data?.length === size;
            commands.push({
                op: pending.op,
                args: pending.args,
                text: pending.mode ? "" : decoder.decode(data?.subarray(0, size)),
                bytes: pending.mode && data ? (owned ? data : data.slice(0, size)) : new Uint8Array(),
            });
            pending = null;
        },
        wire_kind: () => current.kind,
        wire_id: () => current.id,
        wire_status: () => current.status,
        wire_x: () => current.x ?? 0,
        wire_y: () => current.y ?? 0,
        wire_mode: () => mode,
        wire_len: () => input.length,
        wire_byte: (i) => (i >= 0 && i < input.length ? input[i] : -1),
        wire_word: (i) => {
            const remaining = input.length - i;
            if (i < 0 || remaining <= 0) return -1;
            if (remaining >= 3) return input[i] | (input[i + 1] << 8) | (input[i + 2] << 16);
            return remaining === 2 ? input[i] | (input[i + 1] << 8) : input[i];
        },
    };
    let current = null;
    const host = await createHost(bytes, descriptor, { allow: ["custom"], custom });
    return {
        step(event) {
            if (active || !validEvent(event)) throw Error("invalid event");
            current = event;
            mode = event.bytes !== undefined ? 1 : 0;
            input = mode ? event.bytes : new TextEncoder().encode(event.text ?? "");
            commands = [];
            total = 0;
            pending = null;
            active = true;
            try {
                const result = host.call("main");
                if (!int(result) || pending) throw Error("invalid turn");
                return { commands, result };
            } finally {
                active = false;
                current = null;
                scratch = null;
                input = new Uint8Array();
                pending = null;
                commands = [];
            }
        },
        close() {
            host.close();
        },
    };
}
