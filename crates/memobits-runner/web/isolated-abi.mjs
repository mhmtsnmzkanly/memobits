// Validate the small scalar ABI exposed by the isolated host.
export function inspectAbi(bytes) {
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
    const decoder = new TextDecoder("utf-8", {fatal: true, ignoreBOM: true});
    function name(end) {
        const n = uint(end);
        if (n > end - p) throw Error("invalid Wasm name");
        const s = decoder.decode(data.subarray(p, p + n));
        p += n;
        return s;
    }
    function types(end, limit) {
        const n = count(end, limit), values = [];
        for (let i = 0; i < n; i++) {
            const t = byte(end);
            if (![0x7f, 0x7e, 0x7d, 0x7c].includes(t)) throw Error("non-scalar type unsupported");
            values.push(t);
        }
        return values;
    }
    const signatures = [], functions = [];
    const expected = new Map([
        ["memobits:console.write_i32", [[0x7f], []]],
        ["memobits:console.write_scalar", [[0x7f], []]],
        ["memobits:console.flush", [[0x7f], []]],
        ["memobits:console.is_terminal", [[0x7f], [0x7f]]],
        ["memobits:console.console_granted", [[], [0x7f]]],
        ["memobits:wall.unix_ms", [[], [0x7e]]],
        ["memobits:monotonic.elapsed_ns", [[], [0x7e]]],
        ["memobits:random.next_u32", [[], [0x7f]]],
        ...["wall", "monotonic", "random"].map(s => ["memobits:" + s + ".granted", [[], [0x7f]]]),
    ]);
    const matches = (sig, target) => sig && target &&
        sig[0].join() === target[0].join() && sig[1].join() === target[1].join();
    let main;
    while (p < data.length) {
        const id = byte(data.length), length = uint(data.length), end = p + length;
        if (end > data.length) throw Error("truncated Wasm section");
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
                if (!matches(signatures[index], expected.get(key))) throw Error("invalid import signature " + key);
                functions.push(index);
            }
        } else if (id === 3) {
            const n = count(end, 65536);
            for (let i = 0; i < n; i++) functions.push(uint(end));
        } else if (id === 7) {
            const n = count(end, 65536);
            for (let i = 0; i < n; i++) {
                const key = name(end), kind = byte(end), index = uint(end);
                if (key === "main") {
                    if (kind !== 0) throw Error("invalid main signature");
                    main = index;
                }
            }
        } else { p = end; continue; }
        if (p !== end) throw Error("invalid Wasm ABI section");
    }
    if (main === undefined || !matches(signatures[functions[main]], [[], [0x7f]]))
        throw Error("invalid main signature");
}
