// Trusted build descriptor and trusted, bounded guests only.
export async function createHost(bytes, descriptor, {allow = [], write, writeByte, custom, writableRegions = []} = {}) {
    const regions = writableRegions.map(({offset, length}) => {
        if (!Number.isSafeInteger(offset) || !Number.isSafeInteger(length) ||
            offset < 0 || length < 0 || !Number.isSafeInteger(offset + length)) {
            throw RangeError("invalid writable region");
        }
        return {offset, length};
    });
    const expected = descriptor.sha256;
    const callbacks = Object.assign(Object.create(null), custom);
    const required = new Set(descriptor.required);
    const requested = new Set([...required, ...descriptor.optional]);
    const grants = new Set(allow.filter(name => requested.has(name)));
    const data = new Uint8Array(bytes).slice();
    const digest = new Uint8Array(await crypto.subtle.digest("SHA-256", data));
    if (Array.from(digest, n => n.toString(16).padStart(2, "0")).join("") !== expected) {
        throw Error("artifact differs from build descriptor");
    }
    const origin = performance.now();
    let decoder;
    const providers = {
        console: {
            write_i32: value => {
                if (typeof write !== "function") throw Error("missing text output");
                write(`Host i32: ${value}\n`);
            },
            ...(typeof writeByte === "function" ? {write_byte(value) {
                if (!Number.isInteger(value) || value < 0 || value > 255) throw RangeError("invalid byte");
                writeByte(value);
            }} : {}),
            write_str(offset, length) {
                if (typeof write !== "function") throw Error("missing text output");
                const start = offset >>> 0, size = length >>> 0;
                if (start + size > 0xffffffff) throw RangeError("memory range out of bounds");
                const bytes = range(start, size);
                decoder ??= new TextDecoder("utf-8", {fatal: true, ignoreBOM: true});
                let text;
                try {
                    text = decoder.decode(bytes);
                } catch {
                    throw Error("invalid UTF-8 console output");
                }
                write(text);
            },
            write_scalar(value) {
                if (value >= 0xd800 && value <= 0xdfff) throw Error("invalid scalar");
                if (typeof write !== "function") throw Error("missing text output");
                write(String.fromCodePoint(value));
            },
            flush(stream) {
                if (stream !== 1 && stream !== 2) throw Error("invalid output stream");
            },
            is_terminal(stream) {
                if (![0, 1, 2].includes(stream)) throw Error("invalid stream");
                return 0;
            },
        },
        wall: {unix_ms: () => BigInt(Date.now())},
        monotonic: {elapsed_ns: () => BigInt(Math.floor((performance.now() - origin) * 1e6))},
        random: {next_u32: () => crypto.getRandomValues(new Uint32Array(1))[0]},
    };
    if (!Object.keys(callbacks).length) grants.delete("custom");
    if (requested.has("custom")) {
        for (const callback of Object.values(callbacks)) {
            if (typeof callback !== "function") throw Error("invalid callback");
        }
        providers.custom = callbacks;
    }
    if (typeof write !== "function" && typeof writeByte !== "function") grants.delete("console");
    for (const name of required) {
        if (!Object.hasOwn(providers, name) || !grants.has(name)) throw Error(`missing ${name}`);
    }
    const module = await WebAssembly.compile(data);
    const imports = Object.create(null);
    for (const {module: key, name, kind} of WebAssembly.Module.imports(module)) {
        const service = key.slice("memobits:".length);
        if (kind !== "function" || key !== "memobits:" + service ||
            !requested.has(service) || !Object.hasOwn(providers, service)) {
            throw Error(`unsupported import ${key}.${name}`);
        }
        const table = imports[key] ??= Object.create(null);
        const enabled = grants.has(service);
        if (name === (service === "console" ? "console_granted" : "granted")) {
            table[name] = () => Number(enabled);
        } else if (Object.hasOwn(providers[service], name) || (service === "custom" && !enabled)) {
            table[name] = enabled ? providers[service][name] : () => { throw Error(`denied ${service}`); };
        } else {
            throw Error(`unsupported operation ${key}.${name}`);
        }
    }
    let instance = await WebAssembly.instantiate(module, imports);
    if (typeof instance.exports.main !== "function") throw Error("missing main");
    function live() {
        if (!instance) throw Error("host is closed");
        return instance.exports;
    }
    function exportedMemory() {
        const exports = live();
        return exports.memory ?? exports.__mb_entry_memory_v1 ?? exports.__memobits_package_memory_v1;
    }
    function memory() {
        const exported = exportedMemory();
        if (!(exported instanceof WebAssembly.Memory)) throw Error("memory is not exported");
        return exported;
    }
    function range(offset, length) {
        const buffer = memory().buffer;
        if (!Number.isSafeInteger(offset) || !Number.isSafeInteger(length) ||
            offset < 0 || length < 0 || offset > buffer.byteLength - length) {
            throw RangeError("memory range out of bounds");
        }
        return new Uint8Array(buffer, offset, length);
    }
    return {
        call(name, ...args) {
            const fn = live()[name];
            if (typeof fn !== "function") throw Error(`missing function ${name}`);
            try {
                return fn(...args);
            } catch (error) {
                instance = null;
                throw error;
            }
        },
        memoryBytes() {
            const exported = exportedMemory();
            return exported instanceof WebAssembly.Memory ? exported.buffer.byteLength : null;
        },
        readBytes(offset, length) { return range(offset, length).slice(); },
        writeBytes(offset, bytes) {
            const copy = new Uint8Array(bytes);
            if (!regions.some(region => offset >= region.offset &&
                offset <= region.offset + region.length - copy.length)) {
                throw Error("memory write denied");
            }
            range(offset, copy.length).set(copy);
        },
        close() { instance = null; },
    };
}

// Compatibility interface for existing frame-based applications.
export async function launch(bytes, descriptor, options) {
    const host = await createHost(bytes, descriptor, options);
    const step = () => host.call("main");
    step.close = () => host.close();
    return step;
}

export function frames(step, receive, fail) {
    let pending;
    let active = true;
    function frame(time) {
        if (!active) return;
        try {
            if (receive(step(), time) !== false && active) pending = requestAnimationFrame(frame);
        } catch (error) {
            active = false;
            fail(error);
        }
    }
    pending = requestAnimationFrame(frame);
    return () => {
        active = false;
        cancelAnimationFrame(pending);
    };
}
