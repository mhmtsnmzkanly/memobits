import {createHost} from "./host.mjs";

// Tiny synthetic Wasm modules exercise the host contract without a compiler.
function fixture({name = "main", trap = false, service, operation = "answer"} = {}) {
    const text = s => [...new TextEncoder().encode(s)];
    const str = s => [text(s).length, ...text(s)];
    const section = (id, bytes) => [id, bytes.length, ...bytes];
    const imported = service !== undefined;
    const body = trap ? [0, 0, 11] : imported ? [0, 0x10, 0, 11] : [0, 0x41, 42, 11];
    const exports = [2, ...str(name), 0, Number(imported), ...str("memory"), 2, 0];
    return new Uint8Array([
        0, 97, 115, 109, 1, 0, 0, 0,
        ...section(1, [1, 0x60, 0, 1, 0x7f]),
        ...(imported ? section(2, [1, ...str("memobits:" + service), ...str(operation), 0, 0]) : []),
        ...section(3, [1, 0]),
        ...section(5, [1, 0, 1]),
        ...section(7, exports),
        ...section(10, [1, body.length, ...body]),
    ]);
}

export async function contractTest() {
    let checks = 0;
    function check(condition, message) {
        if (!condition) throw Error(message);
        checks++;
    }
    async function rejects(action, fragment) {
        try { await action(); } catch (error) {
            check(String(error.message).includes(fragment), `unexpected error: ${error}`);
            return;
        }
        throw Error(`expected rejection: ${fragment}`);
    }
    async function setup(options, required = [], optional = []) {
        const bytes = fixture(options);
        const digest = new Uint8Array(await crypto.subtle.digest("SHA-256", bytes));
        const sha256 = Array.from(digest, n => n.toString(16).padStart(2, "0")).join("");
        return {bytes, descriptor: {sha256, required, optional}};
    }
    // Re-export the imported writer so the caller controls the exact byte range.
    const str = s => [s.length, ...new TextEncoder().encode(s)];
    const section = (id, bytes) => [id, bytes.length, ...bytes];
    const bytes = new Uint8Array([
        0, 97, 115, 109, 1, 0, 0, 0,
        ...section(1, [2, 0x60, 2, 0x7f, 0x7f, 0, 0x60, 0, 1, 0x7f]),
        ...section(2, [1, ...str("memobits:console"), ...str("write_str"), 0, 0]),
        ...section(3, [1, 1]),
        ...section(5, [1, 0, 1]),
        ...section(7, [3, ...str("main"), 0, 0, ...str("memory"), 2, 0, ...str("grow"), 0, 1]),
        ...section(10, [1, 6, 0, 0x41, 1, 0x40, 0, 11]),
    ]);
    const hash = new Uint8Array(await crypto.subtle.digest("SHA-256", bytes));
    const descriptor = {
        sha256: Array.from(hash, n => n.toString(16).padStart(2, "0")).join(""),
        required: ["console"], optional: [],
    };
    const output = [];
    const textHost = () => createHost(bytes, descriptor, {
        allow: ["console"], write: text => output.push(text),
        writableRegions: [{offset: 0, length: 131072}],
    });
    await rejects(() => createHost(bytes, descriptor, {write() {}}), "missing console");
    const writer = await textHost();
    const sample = "\ufeffİ🌊";
    const encoded = new TextEncoder().encode(sample);
    writer.writeBytes(0, encoded);
    writer.call("main", 0, encoded.length);
    writer.call("main", 65536, 0);
    writer.call("grow");
    writer.writeBytes(65536, encoded);
    writer.call("main", 65536, encoded.length);
    check(output.join("|") === sample + "||" + sample, "UTF-8 output and memory growth");
    writer.close();
    for (const [offset, length] of [[-1, 1], [0, -1], [65536, 1]]) {
        const invalid = await textHost();
        await rejects(() => invalid.call("main", offset, length), "out of bounds");
        await rejects(() => invalid.call("main", 0, 0), "closed");
    }
    const broken = await textHost();
    broken.writeBytes(0, [0xc3]);
    await rejects(() => broken.call("main", 0, 1), "UTF-8");
    check(output.length === 3, "invalid ranges never reach sink");
    const plain = await setup();
    const host = await createHost(plain.bytes, plain.descriptor);
    check(host.call("main") === 42, "main result");
    check(host.memoryBytes() === 65536, "memory size");
    await rejects(() => host.writeBytes(0, [1]), "denied");
    await rejects(() => host.readBytes(65536, 1), "out of bounds");
    await rejects(() => host.readBytes(-1, 1), "out of bounds");
    host.close();
    await rejects(() => host.call("main"), "closed");
    const writable = await createHost(plain.bytes, plain.descriptor, {
        writableRegions: [{offset: 8, length: 2}],
    });
    writable.writeBytes(8, [17, 29]);
    check(writable.readBytes(8, 2).join(",") === "17,29", "byte transfer");
    await rejects(() => writable.writeBytes(9, [1, 2]), "denied");
    writable.close();
    await rejects(() => createHost(plain.bytes, plain.descriptor, {
        writableRegions: [{offset: -1, length: 2}],
    }), "invalid writable region");
    await rejects(() => createHost(plain.bytes, {...plain.descriptor, required: ["unknown"]}), "missing unknown");
    const noMain = await setup({name: "other"});
    await rejects(() => createHost(noMain.bytes, noMain.descriptor), "missing main");
    const custom = await setup({service: "custom"}, ["custom"]);
    await rejects(() => createHost(custom.bytes, custom.descriptor), "missing custom");
    await rejects(() => createHost(custom.bytes, custom.descriptor, {
        custom: {answer: () => 42},
    }), "missing custom");
    const callback = await createHost(custom.bytes, custom.descriptor, {
        allow: ["custom"], custom: {answer: () => 42},
    });
    check(callback.call("main") === 42, "custom callback");
    callback.close();
    const unsupported = await setup({service: "wall", operation: "bogus"}, ["wall"]);
    await rejects(() => createHost(unsupported.bytes, unsupported.descriptor, {allow: ["wall"]}), "unsupported operation");
    const trapping = await setup({trap: true});
    const trapped = await createHost(trapping.bytes, trapping.descriptor);
    await rejects(() => trapped.call("main"), "unreachable");
    await rejects(() => trapped.call("main"), "closed");
    const binary = new Uint8Array([0,97,115,109,1,0,0,0,
        ...section(1, [2,0x60,0,1,0x7f,0x60,1,0x7f,0]),
        ...section(2, [1,...str("memobits:console"),...str("write_byte"),0,1]),
        ...section(3, [1,0]), ...section(7, [1,...str("main"),0,1]),
        ...section(10, [1,8,0,0x41,0x7f,0x10,0,0x41,42,0x0b])]);
    // The signed LEB above represents -1 and must be rejected as an unsigned byte.
    const digest = new Uint8Array(await crypto.subtle.digest("SHA-256", binary));
    const binaryDescriptor = {sha256: Array.from(digest, n => n.toString(16).padStart(2, "0")).join(""),
        required: ["console"], optional: []};
    const invalidByte = await createHost(binary, binaryDescriptor, {allow:["console"], writeByte() {}});
    await rejects(() => invalidByte.call("main"), "invalid byte");
    binary[binary.length - 6] = 63;
    const validDigest = new Uint8Array(await crypto.subtle.digest("SHA-256", binary));
    const validDescriptor = {...binaryDescriptor, sha256: Array.from(validDigest, n => n.toString(16).padStart(2, "0")).join("")};
    const received = [];
    const byteHost = await createHost(binary, validDescriptor, {allow:["console"], writeByte: value => received.push(value)});
    check(byteHost.call("main") === 42 && received[0] === 63, "binary console output");
    byteHost.close();
    await rejects(() => createHost(binary, validDescriptor, {allow:["console"], write() {}}), "unsupported operation");
    return checks;
}
