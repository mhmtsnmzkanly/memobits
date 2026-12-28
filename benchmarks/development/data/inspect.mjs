// Private compiler probe for these import-free fixtures only. V8 supplies
// instruction boundaries so data bytes and LEB operands cannot count as opcodes.
import assert from "node:assert/strict";
import {Session} from "node:inspector";

function disassemble(bytes) {
    const session = new Session();
    session.connect();
    try {
        let scriptId;
        session.post("Debugger.enable");
        session.on("Debugger.scriptParsed", ({params}) => {
            if (params.scriptLanguage === "WebAssembly") scriptId = params.scriptId;
        });
        const module = new WebAssembly.Module(bytes);
        assert.equal(WebAssembly.Module.imports(module).length, 0);
        let result;
        session.post("Debugger.disassembleWasmModule", {scriptId}, (error, data) => {
            result = data;
        });
        assert(result && !result.streamId, "expected one small V8 disassembly chunk");
        return result.chunk;
    } finally { session.disconnect(); }
}

function leb(n) {
    const out = [];
    do {
        const byte = n & 127;
        n >>>= 7;
        out.push(n ? byte | 128 : byte);
    } while (n);
    return Buffer.from(out);
}

function reader(bytes) {
    let pos = 0;
    function take(n) {
        const chunk = bytes.subarray(pos, pos + n);
        pos += n;
        assert(pos <= bytes.length);
        return chunk;
    }
    function num() {
        let value = 0;
        for (let scale = 1; scale <= 2 ** 28; scale *= 128) {
            const [byte] = take(1);
            value += (byte & 127) * scale;
            if (byte < 128) return value;
        }
        throw Error("invalid LEB");
    }
    return {take, num, rest: () => take(bytes.length - pos), pos: () => pos};
}

export function observe(bytes, expected, fixed) {
    const {lines, bytecodeOffsets} = disassemble(bytes);
    const grows = lines.filter(l => l.trim() === "memory.grow").length;
    assert.equal(grows === 0, fixed);
    const memory = lines.find(l => l.startsWith("  (memory "));
    const [, min, max] = memory.match(/ (\d+)(?: (\d+))?\)$/);
    if (fixed) assert.equal(min, max);

    const src = reader(bytes);
    const parts = [src.take(8)];
    let release, reserve, count, staticBytes = 0;
    let fn = -1;
    const copies = new Set();
    lines.forEach((line, i) => {
        if (line.startsWith("  (func ")) fn++;
        if (line.trim() === "global.set $global4") {
            if (release === undefined) release = fn;
            else reserve = fn;
        }
        if (line.trim() === "memory.copy") copies.add(bytecodeOffsets[i]);
    });
    assert.equal(reserve, release + 1, "allocator helper layout changed");
    while (src.pos() < bytes.length) {
        const id = src.take(1);
        const payload = src.take(src.num());
        const start = src.pos() - payload.length;
        const r = reader(payload);
        let body = payload;
        if (id[0] === 6) {
            count = r.num();
            assert(count >= 5 && count < 120);
            // Four new mutable i32 globals for live count, peak, bytes and scratch.
            body = Buffer.concat([leb(count + 4), r.rest(),
                ...Array(4).fill(Buffer.from([0x7f, 1, 0x41, 0, 0x0b]))]);
        } else if (id[0] === 7) {
            const fields = [leb(r.num() + 5), r.rest()];
            for (const [key, kind, index] of [["mem", 2, 0], ["cursor", 3, 3],
                ["live", 3, count], ["peak", 3, count + 1], ["copied", 3, count + 2]]) {
                fields.push(leb(key.length), Buffer.from(key), Buffer.from([kind, index]));
            }
            body = Buffer.concat(fields);
        } else if (id[0] === 10) {
            const n = r.num();
            const code = [leb(n)];
            const live = count, peak = count + 1, moved = count + 2, temp = count + 3;
            for (let i = 0; i < n; i++) {
                const block = r.take(r.num());
                const offset = start + r.pos() - block.length;
                const edits = [];
                if (i === release) {
                    const locals = reader(block);
                    for (let j = locals.num(); j--; ) { locals.num(); locals.take(1); }
                    // If the release argument is nonzero, decrement live.
                    edits.push([locals.pos(), [0x20, 0, 4, 0x40, 0x23, live, 0x41, 1,
                        0x6b, 0x24, live, 0x0b]]);
                }
                if (i === reserve) {
                    // Successful reservations fall through with local 1. A failed
                    // reservation returns zero early and skips both increments.
                    assert.deepEqual([...block.subarray(-3)], [0x20, 1, 0x0b]);
                    edits.push([block.length - 1, [0x23, live, 0x41, 1, 0x6a, 0x24, live,
                        0x23, live, 0x23, peak, 0x4b, 4, 0x40, 0x23, live, 0x24, peak, 0x0b]]);
                }
                for (const at of copies) {
                    if (at < offset || at >= offset + block.length) continue;
                    assert.equal(block[at - offset], 0xfc);
                    // Preserve memory.copy length on the stack after adding it.
                    edits.push([at - offset, [0x24, temp, 0x23, moved, 0x23, temp, 0x6a,
                        0x24, moved, 0x23, temp]]);
                    copies.delete(at);
                }
                let cursor = 0;
                const chunks = [];
                for (const [at, patch] of edits.sort((a, b) => a[0] - b[0])) {
                    chunks.push(block.subarray(cursor, at), Buffer.from(patch));
                    cursor = at;
                }
                const patched = Buffer.concat([...chunks, block.subarray(cursor)]);
                code.push(leb(patched.length), patched);
            }
            body = Buffer.concat(code);
        } else if (id[0] === 11) {
            for (let n = r.num(); n--; ) {
                assert.equal(r.num(), 0);
                assert.equal(r.num(), 0x41);
                r.num();
                assert.equal(r.num(), 0x0b);
                staticBytes += r.take(r.num()).length;
            }
        }
        parts.push(id, leb(body.length), body);
    }
    assert.equal(copies.size, 0);
    const e = new WebAssembly.Instance(new WebAssembly.Module(Buffer.concat(parts))).exports;
    const base = e.cursor.value;
    assert.equal(e.main(), expected);
    assert.equal(e.live.value, 0);
    assert(e.peak.value > 0);
    const view = new DataView(e.mem.buffer);
    let retainedBlocks = 0, pos = base;
    while (pos < e.cursor.value) {
        retainedBlocks++;
        pos += 8 + view.getUint32(pos, true);
    }
    assert.equal(pos, e.cursor.value);
    return {initialPages: Number(min), finalPages: view.byteLength / 65536, grows,
        staticBytes, highWaterBytes: pos - base, peakLiveBlocks: e.peak.value,
        retainedBlocks, copyBytes: e.copied.value >>> 0,
        indirectSites: lines.filter(l => l.includes("call_indirect")).length};
}
