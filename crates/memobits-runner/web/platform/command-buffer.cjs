// Run with node --test command-buffer.cjs. Mirror build.py's flat module layout.
const assert = require("node:assert/strict");
const fs = require("node:fs");
const os = require("node:os");
const path = require("node:path");
const { pathToFileURL } = require("node:url");
const { test, before, after } = require("node:test");
const { fixture } = require("./security.cjs");

const dir = fs.mkdtempSync(path.join(os.tmpdir(), "memobits-wire-"));
let transport;
before(async () => {
    for (const file of ["transport.mjs", "../host.mjs", "../isolated-limits.mjs"]) {
        fs.copyFileSync(path.join(__dirname, file), path.join(dir, path.basename(file)));
    }
    transport = await import(pathToFileURL(path.join(dir, "transport.mjs")));
});
after(() => fs.rmSync(dir, { recursive: true, force: true }));

// Nonnegative i32.const, using signed LEB128.
function constant(n) {
    return n < 64 ? [65, n] : [65, (n & 127) | 128, ...constant(n >>> 7).slice(1)];
}
const call = (index, ...args) => [...args.flatMap(constant), 16, index];
const begin = (mode) => call(0, 1, 2, 3, 4, 5, 6, 7, mode);
const push = (word, count) => call(1, word, count);
const forward = (offset, count) => call(2, offset, count);
const finish = call(3);
const event = { kind: 1, id: 1, status: 0, bytes: new Uint8Array() };
async function guest(t, body, limits) {
    const { bytes, descriptor } = fixture([...body.flat(), ...constant(42)], [
        ["wire_begin", 8, false],
        ["wire_push", 2, false],
        ["wire_forward", 2, false],
        ["wire_finish", 0, false],
        ["wire_word", 1, true],
    ]);
    const host = await transport.createTransport(Uint8Array.from(bytes), descriptor, limits);
    t.after(() => host.close());
    return host;
}

test("packed words are little endian with zero-padded tails and exact output widths", async (t) => {
    const copy = (offset, count) => [...call(4, offset), ...constant(count), 16, 1];
    const host = await guest(t, [
        begin(1), copy(0, 3), copy(1, 3), copy(2, 3), copy(3, 3),
        copy(4, 2), copy(5, 1), push(0xff, 1), push(0xffff, 2), push(0xffffff, 3), finish,
    ]);
    const bytes = Uint8Array.of(99, 1, 128, 254, 255, 255, 255, 99).subarray(1, 7);
    assert.deepEqual([...host.step({ ...event, bytes }).commands[0].bytes], [
        1, 128, 254, 128, 254, 255, 254, 255, 255, 255, 255, 255,
        255, 255, 255, 255, 255, 255, 255, 255, 255,
    ]);
    const tail = await guest(t, [begin(1), copy(4, 3), copy(5, 3), finish]);
    assert.deepEqual([...tail.step({ ...event, bytes }).commands[0].bytes], [255, 255, 0, 255, 0, 0]);
});

test("packed reads outside input return -1", async (t) => {
    for (const [offset, bytes] of [[-1, [1]], [0, []], [1, [1]], [2147483647, [1]]]) {
        const index = offset === -1 ? [65, 127] : constant(offset);
        // Return wire_word(index) directly from main.
        const host = await guest(t, [[...index, 16, 4, 15]]);
        assert.equal(host.step({ ...event, bytes: Uint8Array.from(bytes) }).result, -1);
    }
});

test("forward and mixed commands transfer privately, even from a Wasm memory view", async (t) => {
    const host = await guest(t, [
        begin(1), forward(0, 5), finish,
        begin(1), push(0x030201, 3), forward(1, 2), push(0x0706, 2), finish,
        begin(1), forward(5, 0), finish, begin(0), finish,
    ]);
    const memory = new WebAssembly.Memory({ initial: 1 });
    const bytes = new Uint8Array(memory.buffer, 42, 5);
    bytes.set([3, 4, 5, 6, 7]);
    const { commands } = host.step({ ...event, bytes });
    const buffers = commands.map(({ bytes }) => {
        assert.equal(bytes.byteOffset, 0);
        assert.equal(bytes.buffer.byteLength, bytes.length);
        return bytes.buffer;
    });
    const copy = structuredClone(commands, { transfer: buffers });
    assert.equal(commands[0].bytes.length, 0);
    assert.deepEqual([...bytes], [3, 4, 5, 6, 7]);
    memory.grow(1);
    assert.deepEqual(copy.map((c) => [...c.bytes]), [[3, 4, 5, 6, 7], [1, 2, 3, 4, 5, 6, 7], [], []]);
    assert.equal(copy[3].text, "");
});

test("UTF-8 across writes, malformed text closes the host", async (t) => {
    const host = await guest(t, [begin(0), forward(0, 2), push(0xac, 1), finish]);
    const valid = { ...event, bytes: undefined, text: "€" };
    assert.equal(host.step(valid).commands[0].text, "€");
    assert.throws(() => host.step({ ...valid, text: "ab" }), TypeError);
    assert.throws(() => host.step(valid), /host is closed/);
});

test("bounds, mode, word and turn validation", async (t) => {
    for (const [body, error] of [
        [[begin(1), forward(1, 0)], /invalid forward/],
        [[begin(0), forward(0, 0)], /invalid forward/],
        [[begin(1), push(256, 1)], /invalid word/],
        [[begin(1), push(0x10000, 2)], /invalid word/],
        [[begin(1), push(0x1000000, 3)], /invalid word/],
        [[begin(1), [65, 127, ...constant(3), 16, 1]], /invalid word/], // -1
        [[begin(1), push(0, 0)], /invalid word/],
        [[begin(1), push(0, 4)], /invalid word/],
        [[begin(1)], /invalid turn/],
        [Array(transport.MAX_COMMANDS + 1).fill([begin(1), finish]).flat(), /command budget exceeded/],
    ]) {
        const host = await guest(t, body);
        assert.throws(() => host.step(event), error);
    }
});

test("command and turn quotas apply independently", async (t) => {
    const n = transport.MAX_BYTES;
    const full = { ...event, bytes: new Uint8Array(n) };
    const body = [begin(1), forward(0, n), push(1, 1), finish];
    const over = await guest(t, body, { turnBytes: n + 1 });
    assert.throws(() => over.step(full), /command byte budget exceeded/);
    const split = [begin(1), forward(0, n), finish, begin(1), push(1, 1), finish];
    const limited = await guest(t, split);
    assert.throws(() => limited.step(full), /turn byte budget exceeded/);
    const allowed = await guest(t, split, { turnBytes: n + 1 });
    assert.equal(allowed.step(full).commands[0].bytes.buffer.byteLength, n);
});

test("repeated pushes isolate full, partial and grown buffers across turns", async (t) => {
    const repeat = (byte) => Array(85).fill(push(byte * 0x010101, 3));
    const host = await guest(t, [
        begin(1), ...repeat(1), forward(0, 1), finish,
        begin(1), ...repeat(2), finish,
        begin(1), ...repeat(3), forward(0, 2), finish,
        begin(0), push(65, 1), finish,
        begin(1), push(9, 1), finish,
    ]);
    const run = (a, b) => host.step({ ...event, bytes: Uint8Array.of(a, b) }).commands;
    const first = run(4, 5);
    const second = run(6, 7);
    const buffers = first.map(({ bytes }) => bytes.buffer);
    const copy = structuredClone(first, { transfer: buffers });
    for (const [commands, a, b] of [[copy, 4, 5], [second, 6, 7]]) {
        assert.deepEqual(commands.map((c) => c.bytes.buffer.byteLength), [256, 255, 257, 0, 1]);
        assert.deepEqual([...commands[0].bytes], [...Array(255).fill(1), a]);
        assert.deepEqual([...commands[1].bytes], Array(255).fill(2));
        assert.deepEqual([...commands[2].bytes], [...Array(255).fill(3), a, b]);
        assert.equal(commands[3].text, "A");
        assert.deepEqual([...commands[4].bytes], [9]);
    }
});
