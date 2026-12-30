// Build benchmarks/state-session as a standalone Core library first.
import assert from "node:assert/strict";
import {readFile} from "node:fs/promises";
import {openListSession} from "./list-session.mjs";

const image = await readFile(process.argv[2]);
const open = options => openListSession(image, options);

for (const maxBytes of [0, -1, 1.5, 2 ** 28 + 1]) {
    await assert.rejects(open({maxBytes}), RangeError);
}
// Valid Core module with no package interface.
await assert.rejects(openListSession(Uint8Array.of(0, 97, 115, 109, 1, 0, 0, 0)));

function checkClosed(session) {
    assert.throws(() => session.snapshot());
    assert.throws(() => session.step("step", 0));
    assert.throws(() => session.restore(new Uint32Array(1)));
    assert.throws(() => session.start("start", 1));
    assert.throws(() => session.stats());
    session.close();
    session.close();
}

{
    const a = await open({maxBytes: 4});
    const b = await open();
    b.start("start", 2);
    assert.throws(() => a.start("start", 2), RangeError);
    checkClosed(a);
    assert.equal(b.query("peek", 1), 1);
    b.close();
}

// Shape errors never transfer the owner or enter a guest function.
{
    const s = await open({maxBytes: 16});
    assert.throws(() => s.snapshot());
    assert.throws(() => s.step("step", 1));
    assert.throws(() => s.start("peek", 0));
    s.start("start", 4);
    const initial = s.stats();
    assert.equal(initial.length, 4);
    assert.equal(initial.bytesRead, 0);
    assert.equal(initial.bytesWritten, 0);
    assert.throws(() => s.start("start", 4));
    assert.throws(() => s.query("step", 1));
    assert.throws(() => s.step("preview", 1));
    assert.throws(() => s.step("peek", 0));
    assert.throws(() => s.query("__memobits_package_release_v1", 0));
    assert.throws(() => s.step("step"));
    assert.throws(() => s.step("step", 1, 2));
    for (const n of [-1, 2 ** 32, 0.5, NaN, Infinity, "1"]) {
        assert.throws(() => s.step("step", n));
    }
    assert.throws(() => s.restore(new Float64Array(1)));
    assert.throws(() => s.restore(new Uint32Array(5)));
    assert.throws(() => s.snapshot(-1));
    assert.throws(() => s.snapshot(3, 2));
    assert.throws(() => s.snapshot(1, -1));
    assert.throws(() => s.snapshot(1.5, 1));
    assert.deepEqual(s.stats(), initial);
    s.step("step", 0xffffffff);
    assert.equal(s.query("peek", 0), 0xffffffff);
    assert.equal(s.stats().calls, initial.calls + 2);
    assert.equal(s.stats().bytesRead, 0);
    assert.equal(s.stats().bytesWritten, 0);
    const snapshot = s.snapshot(1, 2);
    assert.deepEqual(snapshot, Uint32Array.of(0, 1));
    snapshot.fill(99);
    assert.equal(s.stats().bytesRead, 8);
    const preview = s.query("preview", 20);
    assert.deepEqual(preview, Uint32Array.of(0xffffffff, 0, 1, 2));
    preview.fill(99);
    assert.equal(s.stats().bytesRead, 24);
    assert.deepEqual(s.snapshot(4), new Uint32Array(0));
    assert.deepEqual(s.snapshot(2), Uint32Array.of(1, 2));
    s.close();
    checkClosed(s);
}

// Alternate empty and nonempty result descriptors between owned steps.
// Rejected scalars must leave the active owner and counters untouched.
{
    const s = await open();
    s.start("start", 2);
    for (let i = 1; i <= 128; i++) {
        s.step("step", 1);
        const before = s.stats();
        assert.throws(() => s.step("step", -1), TypeError);
        assert.deepEqual(s.stats(), before);
        assert.deepEqual(s.query("preview", i % 2), i % 2 ? Uint32Array.of(i) : new Uint32Array(0));
        assert.equal(s.query("peek", 1), i + 1);
    }
    assert.equal(s.stats().calls, 385);
    assert.equal(s.stats().bytesWritten, 0);
    assert.equal(s.stats().bytesRead, 256);
    s.close();
}

// The session copies only the selected input range and owns its storage.
{
    const s = await open();
    const values = Uint32Array.of(99, 4, 5, 99);
    const part = values.subarray(1, 3);
    for (const key of ["constructor", "byteOffset", "buffer", "byteLength"]) {
        Object.defineProperty(part, key, {get() { assert.fail("Unexpected input accessor"); }});
    }
    assert.throws(() => s.restore(new Uint32Array(new SharedArrayBuffer(8))));
    const shared = new SharedArrayBuffer(4);
    const disguised = new Uint32Array(shared);
    Object.setPrototypeOf(shared, ArrayBuffer.prototype);
    assert.throws(() => s.restore(disguised));
    assert.throws(() => s.restore(new Int32Array(2)));
    assert.throws(() => s.restore({constructor: Uint32Array}));
    const detached = new Uint32Array(2);
    structuredClone(detached.buffer, {transfer:[detached.buffer]});
    assert.throws(() => s.restore(detached));
    if (ArrayBuffer.prototype.resize) {
        const storage = new ArrayBuffer(16, {maxByteLength: 32});
        const range = new Uint32Array(storage, 4, 2);
        storage.resize(4);
        assert.throws(() => s.restore(range));
    }
    s.restore(part);
    values.fill(0);
    assert.equal(s.stats().bytesWritten, 8);
    assert.deepEqual(s.snapshot(), Uint32Array.of(4, 5));
    s.restore(Uint32Array.of(13));
    assert.deepEqual(s.snapshot(), Uint32Array.of(13));
    s.restore(Uint32Array.of(17, 23));
    assert.deepEqual(s.snapshot(), Uint32Array.of(17, 23));
    assert.equal(s.stats().restoreAllocations, 1);
    assert.equal(s.stats().restoreReuses, 2);
    const dest = Uint32Array.of(3, 0, 4);
    const slot = dest.subarray(1, 2);
    assert.throws(() => s.readInto(disguised));
    assert.throws(() => s.readInto(detached));
    assert.throws(() => s.readInto(new Float64Array(1)));
    assert.throws(() => s.readInto(dest));
    assert.throws(() => s.readInto(slot, -1));
    assert.throws(() => s.readInto(slot, 2));
    assert.deepEqual(dest, Uint32Array.of(3, 0, 4));
    assert.throws(() => s.queryInto(slot, "peek", 1));
    assert.throws(() => s.queryInto(new Float64Array(2), "preview", 2));
    assert.throws(() => s.queryInto(slot, "preview", 2), RangeError);
    assert.deepEqual(dest, Uint32Array.of(3, 0, 4));
    assert.equal(s.queryInto(dest, "preview", 2), 2);
    assert.deepEqual(dest, Uint32Array.of(17, 23, 4));
    assert.equal(s.queryInto(slot, "preview", 0), 0);
    dest.set([3, 0, 4]);
    const beforeRead = s.stats().bytesRead;
    assert.equal(s.readInto(slot, 1), slot);
    assert.equal(s.stats().bytesRead - beforeRead, 4);
    assert.deepEqual(dest, Uint32Array.of(3, 23, 4));
    slot.fill(0);
    assert.equal(s.query("peek", 1), 23);
    s.step("resize", 0);
    assert.deepEqual(s.query("preview", 1), new Uint32Array(0));
    s.step("step", 1);
    assert.equal(s.stats().length, 0);
    s.restore(Uint32Array.of(42));
    const before = s.stats().pages;
    s.step("resize", 400000);
    assert.ok(s.stats().pages > before);
    assert.equal(s.query("peek", 0), 42);
    assert.equal(s.query("peek", 399999), 399999);
    s.step("resize", 2);
    assert.deepEqual(s.snapshot(), Uint32Array.of(42, 1));
    s.close();
}

// Repeated replacement and borrowed list output must reclaim both payloads.
{
    const s = await open();
    const data = new Uint32Array(2048);
    function round(i) {
        data[1] = i;
        s.restore(data);
        s.step("step", 1);
        assert.equal(s.query("preview", data.length)[1], i + 1);
    }
    for (let i = 0; i < 10; i++) round(i);
    const pages = s.stats().pages;
    for (let i = 0; i < 256; i++) round(i);
    assert.equal(s.stats().pages, pages);
    s.close();
}

for (const [name, Type] of [["bytes", Uint8Array], ["doubles", Float64Array]]) {
    const s = await open();
    s.start(name, 257);
    assert.deepEqual(s.snapshot(255), Type.of(255, 256));
    assert.throws(() => s.step("step", 1));
    assert.throws(() => s.query("peek", 1));
    const values = Type.of(0.125, -7, 1.5);
    s.restore(values);
    assert.deepEqual(s.snapshot(), values);
    s.close();
}

// Both borrowed and consuming traps retire the instance, as do untrusted
// output lengths. Never retry on memory after ownership may have changed.
for (const invoke of [
    s => s.query("peek", 2),
    s => s.step("fail", 2),
    s => s.step("resize", 3),
]) {
    const s = await open({maxBytes: 8});
    s.start("start", 2);
    assert.throws(() => invoke(s));
    checkClosed(s);
}
console.log("List session lifecycle, transfer, growth and failure checks passed");
