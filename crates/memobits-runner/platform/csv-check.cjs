// Drive the compiled CSV guest with exact chunk boundaries, independent of HTTP buffering.
const assert = require("node:assert/strict");
const fs = require("node:fs");
const moduleBytes = fs.readFileSync(process.argv[2]);
const guest = new WebAssembly.Module(moduleBytes);
const packed = WebAssembly.Module.imports(guest).some(i => i.name === "wire_word");

function replay(chunks, expected, startId = 4, status = 0, mode = 1) {
    let id = startId, data, last, command, finished;
    let lengths = 0, reads = 0;
    const wire = {
        wire_mode: () => mode, wire_kind: () => 2, wire_id: () => id, wire_status: () => status,
        wire_x: () => Number(last),
        wire_len() { lengths++; return data.length; },
        wire_byte(i) {
            assert.ok(i >= 0 && i < data.length);
            reads++;
            return data[i];
        },
        wire_word(i) {
            assert.ok(i >= 0 && i < data.length);
            reads++;
            return data.readUIntLE(i, Math.min(3, data.length - i));
        },
        wire_begin(...args) { assert.equal(command, undefined); command = args; },
        wire_push() { assert.fail("unexpected stream command payload"); },
        wire_finish() {
            assert.ok(command);
            assert.equal(finished, false);
            finished = true;
        },
    };
    const { main } = new WebAssembly.Instance(guest, {"memobits:custom": wire}).exports;
    for (const [index, chunk] of chunks.entries()) {
        data = chunk;
        last = index === chunks.length - 1;
        command = undefined;
        finished = false;
        const result = main();
        assert.equal(finished, true);
        if (last || result < 0) {
            assert.equal(result, expected);
            assert.deepEqual(command, [122, 1, 0, 0, 0, 0, 0, 0]);
            if (status || !mode) {
                assert.equal(lengths, 0);
                assert.equal(reads, 0);
            } else assert.equal(lengths, index + 1);
            if (expected >= 0) {
                assert.equal(reads, chunks.reduce((sum, b) =>
                    sum + Math.ceil(b.length / (packed ? 3 : 1)), 0));
            }
            return {lengths, reads};
        }
        assert.equal(result, 0);
        id = command[1];
        assert.deepEqual(command, [121, id, 1, 65536, 0, 0, 0, 0]);
    }
    assert.fail("missing final turn");
}

// A failed pull, dispatch denial or text body must close without reading bytes.
for (const status of [1, 2, 3, 4]) replay([Buffer.from("1,2\n")], -1, 4, status);
replay([Buffer.from("1,2\n")], -1, 4, 0, 0);
for (const [text, result] of [
    ["", 0], ["1,2\n", 1], ["10,2\n3,444\n", 2], ["1,2\n3,", -3],
    ["1,2\n,3\n", -2], ["1,2\r\n", -2], ["1,\0\n", -2], ["1,é\n", -2],
]) {
    const bytes = Buffer.from(text);
    for (let split = 0; split <= bytes.length; split++) {
        replay([bytes.subarray(0, split), bytes.subarray(split)], result);
    }
}
replay([Buffer.from("1,2\n")], -4, (500000000 + 1) * 4);
const input = Buffer.from("101,12\n102,30\n".repeat(80000));
const chunks = [];
for (let i = 0; i < input.length; i += 65536) chunks.push(input.subarray(i, i + 65536));
console.log("CSV controlled replay", replay(chunks, 160000));
