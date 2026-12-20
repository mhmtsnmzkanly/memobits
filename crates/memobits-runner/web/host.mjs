// Trusted build descriptor and trusted, bounded guests only.
export async function launch(bytes, descriptor, {allow = [], write, custom} = {}) {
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
    const providers = {
        console: {
            write_i32: value => write(`Host i32: ${value}\n`),
            write_scalar(value) {
                if (value >= 0xd800 && value <= 0xdfff) throw Error("invalid scalar");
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
    if (typeof write !== "function") grants.delete("console");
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
    const instance = await WebAssembly.instantiate(module, imports);
    if (typeof instance.exports.main !== "function") throw Error("missing main");
    return () => instance.exports.main();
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
