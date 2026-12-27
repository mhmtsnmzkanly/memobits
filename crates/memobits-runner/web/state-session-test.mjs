// Run against the trusted Core library built from benchmarks/record-session.
import assert from "node:assert/strict";
import {readFile} from "node:fs/promises";
import {openStateSession} from "./list-session.mjs";

const image = await readFile(process.argv[2]);
const open = (options = {}) => openStateSession(image, {dispose: "dispose", ...options});

function checkClosed(s) {
    assert.throws(() => s.stats());
    assert.throws(() => s.query("peek", 0));
    assert.throws(() => s.start("start", 1));
    s.close();
    s.close();
}

// Reject invalid disposal contracts before the guest can construct an owner.
await assert.rejects(openStateSession(image));
for (const dispose of ["missing", "peek", "update", "step", "__memobits_package_release_v1"]) {
    await assert.rejects(open({dispose}));
}
await assert.rejects(open({maxBytes: 0}));

// Keep valid Core bytes around invalid version and record layout metadata.
{
    const section = Buffer.from(WebAssembly.Module.customSections(
        await WebAssembly.compile(image), "memobits.package.interface",
    )[0]);
    const start = image.indexOf(section);
    assert.ok(start >= 0);
    const metadata = JSON.parse(section);
    const state = m => m.types.find(t => t.name === "State");
    for (const change of [
        m => { m.format_version = 99; },
        m => { state(m).align = 3; },
        m => { state(m).size -= state(m).align; },
        m => { state(m).fields.at(-1).offset -= 4; },
    ]) {
        const altered = structuredClone(metadata);
        change(altered);
        const payload = Buffer.from(JSON.stringify(altered));
        assert.equal(payload.length, section.length);
        const broken = Buffer.from(image);
        payload.copy(broken, start);
        await assert.rejects(openStateSession(broken, {dispose: "dispose"}));
    }
}

{
    const s = await open();
    assert.equal(s.snapshot, undefined);
    assert.throws(() => s.query("peek", 0));
    assert.throws(() => s.start("nested", 2));
    s.start("start", 3);
    const initial = s.stats();
    assert.throws(() => s.start("start", 2));
    assert.throws(() => s.load("load", Uint32Array.of(1)));
    assert.throws(() => s.query("bad", 0));
    assert.throws(() => s.query("nested_peek", 0));
    assert.throws(() => s.query("step", 2));
    assert.throws(() => s.query("update", 2));
    assert.throws(() => s.update("peek", 0));
    assert.throws(() => s.step("update", 2));
    assert.throws(() => s.step("dispose"));
    assert.throws(() => s.step("step", -1));
    assert.throws(() => s.queryInto(new Uint8Array(4), "preview", 1));
    assert.deepEqual(s.stats(), initial);

    s.step("step", 4);
    assert.equal(s.update("update", 3), 2);
    assert.equal(s.query("peek", 2), 9);
    assert.equal(s.stats().calls, initial.calls + 3);
    assert.equal(s.stats().bytesRead, 0);
    assert.equal(s.stats().bytesWritten, 0);

    const out = new Uint32Array(5).fill(99);
    assert.throws(() => s.queryInto(out.subarray(0, 1), "preview", 2), RangeError);
    assert.deepEqual(out, new Uint32Array(5).fill(99));
    assert.equal(s.queryInto(out.subarray(1, 4), "preview", 2), 2);
    assert.deepEqual(out, Uint32Array.of(99, 7, 8, 99, 99));
    assert.equal(s.stats().bytesRead, 8);

    const words = s.query("save");
    assert.deepEqual(words, Uint32Array.of(2, 7, 8, 9));
    assert.equal(s.stats().bytesRead, 24);
    const other = await open({maxBytes: 16});
    assert.throws(() => other.load("load", new Uint32Array(5)));
    assert.throws(() => other.load("load", new Uint8Array(4)));
    other.load("load", words);
    assert.equal(other.stats().bytesWritten, words.byteLength);
    words.fill(0);
    assert.equal(other.update("update", 1), 3);
    assert.deepEqual(other.query("save"), Uint32Array.of(3, 8, 9, 10));
    other.close();
    checkClosed(other);
    assert.equal(s.query("peek", 2), 9);
    s.close();
    checkClosed(s);
}

// The eight-byte aligned record also owns dynamically allocated strings.
// A unit-returning disposer is a valid consuming export.
{
    const stock = await open({dispose: "close_inventory"});
    assert.throws(() => stock.start("start", 1));
    assert.throws(() => stock.start("inventory", Infinity));
    stock.start("inventory", 2.5);
    assert.equal(stock.update("restock", 3), 3);
    assert.equal(stock.update("restock", 10), 13);
    assert.equal(stock.query("value"), 32.5);
    assert.throws(() => stock.query("peek", 0));
    assert.equal(stock.stats().bytesRead, 0);
    stock.close();
    checkClosed(stock);
}

// The limit governs copied lists. Internal state can be larger.
{
    const s = await open({maxBytes:4});
    s.start("start", 4);
    assert.equal(s.query("peek", 3), 3);
    assert.throws(() => s.query("preview", 2), RangeError);
    checkClosed(s);
}

// Every resize reconstructs the record and all of its owned inner lists.
// A leak on either the moved input or a temporary preview grows memory here.
{
    const s = await open();
    s.load("load", new Uint32Array(0));
    assert.deepEqual(s.query("save"), Uint32Array.of(0));
    const initial = s.stats().pages;
    s.step("resize", 48000);
    assert.ok(s.stats().pages > initial);
    assert.equal(s.query("peek", 47999), 47999);
    s.step("resize", 0);
    const preview = new Uint32Array(2048);
    function cycle() {
        s.step("resize", preview.length);
        s.step("step", 1);
        assert.equal(s.queryInto(preview, "preview", preview.length), preview.length);
        assert.equal(preview[2047], 2048);
        s.step("resize", 0);
    }
    for (let i = 0; i < 10; i++) cycle();
    const warm = s.stats().pages;
    for (let i = 0; i < 128; i++) cycle();
    assert.equal(s.stats().pages, warm);
    s.close();
}

{
    const s = await open({dispose: "nested_dispose"});
    assert.throws(() => s.start("start", 3));
    s.start("nested", 4);
    assert.throws(() => s.query("peek", 0));
    assert.equal(s.query("nested_peek", 3), 3);
    s.close();
}

for (const trap of [s => s.step("fail", 1), s => s.query("peek", 1)]) {
    const s = await open();
    s.start("start", 1);
    assert.throws(() => trap(s));
    checkClosed(s);
}
{
    // The limit applies to transfers, not the size of private guest records.
    const s = await open({maxBytes: 4});
    s.start("start", 2);
    assert.equal(s.query("peek", 1), 1);
    assert.throws(() => s.query("preview", 2), RangeError);
    checkClosed(s);
}
{
    const s = await open({maxBytes:64});
    const out = new Uint32Array(18).fill(99);
    assert.throws(() => s.fillInto(out, "fill", 0));
    s.start("start", 24);
    const before = s.stats();
    assert.throws(() => s.fillInto(out, "preview", 0), TypeError);
    assert.throws(() => s.fillInto(out, "fill", -1), TypeError);
    assert.throws(() => s.fillInto(new Float64Array(16), "fill", 0), TypeError);
    assert.throws(() => s.fillInto(out.subarray(0, 15), "fill", 0), RangeError);
    assert.deepEqual(s.stats(), before);
    assert.equal(s.fillInto(out.subarray(1), "fill", 21), 3);
    assert.deepEqual([...out.slice(0, 5)], [99, 21, 22, 23, 99]);
    assert.equal(s.fillInto(out, "fill", 0xffffffff), 0);
    assert.equal(s.stats().bytesRead, 12);
    s.step("resize", 48000);
    for (let i = 0; i < 1024; i++) {
        assert.equal(s.fillInto(out, "fill", i), 16);
        assert.equal(out[15], i + 15);
    }
    assert.equal(s.stats().projectionAllocations, 1);
    out.fill(99);
    assert.throws(() => s.fillInto(out, "invalid_count"), RangeError);
    assert.ok(out.every(v => v === 99));
    checkClosed(s);
}
{
    const s = await open({maxBytes:63});
    s.start("start", 16);
    assert.throws(() => s.fillInto(new Uint32Array(16), "fill", 0), RangeError);
    assert.equal(s.stats().projectionAllocations, 0);
    s.close();
}
{
    const s = await open({dispose:"close_manifest"});
    s.start("manifest");
    assert.throws(() => s.fillInto(new Uint32Array(16), "fill", 0), TypeError);
    for (let i = 0; i < 256; i++) assert.equal(s.update("dispatch", 7), 3);
    assert.equal(s.query("cargo_count"), 1792);
    s.close();
    checkClosed(s);
}

{
    const s = await open({dispose:"close_shipments"});
    assert.throws(() => s.start("nested", 1), TypeError);
    s.start("shipments");
    assert.equal(s.query("received"), 42);
    assert.throws(() => s.query("nested_peek", 0), TypeError);
    s.close();
    checkClosed(s);
}
console.log("Opaque state ownership, disposal, growth and persistence checks passed");
