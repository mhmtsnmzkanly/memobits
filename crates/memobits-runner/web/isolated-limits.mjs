// Inspect memory declarations before compilation or instantiation.
export function inspectMemory(bytes, maxPages) {
    const data = new Uint8Array(bytes);
    let pos = 0;
    function byte(end) {
        if (pos >= end) throw Error("truncated Wasm");
        return data[pos++];
    }
    function u32(end) {
        let value = 0;
        for (let i = 0; i < 5; i++) {
            const b = byte(end);
            if (i === 4 && b > 15) throw Error("invalid Wasm integer");
            value += (b & 127) * 2 ** (7 * i);
            if (!(b & 128)) return value;
        }
        throw Error("invalid Wasm integer");
    }
    if (data.length < 8 || ![0,97,115,109,1,0,0,0].every((v,i) => data[i] === v))
        throw Error("expected Core Wasm version 1");
    pos = 8;
    let memories = 0;
    while (pos < data.length) {
        const id = byte(data.length);
        const size = u32(data.length);
        const end = pos + size;
        if (end > data.length) throw Error("truncated Wasm section");
        // Imports are checked using the engine's validated module before instantiation.
        if (id === 4 && u32(end) !== 0) throw Error("tables unsupported");
        if (id === 5) {
            const count = u32(end);
            memories += count;
            if (memories > 1) throw Error("multiple memories unsupported");
            for (let i = 0; i < count; i++) {
                const flags = u32(end);
                // Require a bounded, unshared, 32-bit memory.
                if (flags !== 1) throw Error("bounded unshared memory required");
                const min = u32(end), max = u32(end);
                if (min > max || max > maxPages) throw Error("memory budget exceeded");
            }
            if (pos !== end) throw Error("invalid memory section");
        }
        pos = end;
    }
}
