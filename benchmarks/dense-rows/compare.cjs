// Only for two trusted builds of the dense-rows fixture. This measures the
// Core adapter and guest, excluding the Component host's lift and lower.
const fs = require('node:fs');
const assert = require('node:assert/strict');

function modules(path) {
    const bytes = fs.readFileSync(path);
    const result = [];
    let p = 8;
    while (p < bytes.length) {
        const kind = bytes[p++];
        let length = 0;
        for (let shift = 0; ; shift += 7) {
            assert(shift <= 28 && p < bytes.length);
            const b = bytes[p++];
            length += (b & 127) * 2 ** shift;
            if (!(b & 128)) break;
        }
        assert(p + length <= bytes.length);
        if (kind === 1) result.push(new WebAssembly.Module(bytes.subarray(p, p + length)));
        p += length;
    }
    assert.equal(result.length, 2);
    return result;
}

function create(path) {
    const [guest, adapter] = modules(path);
    const g = new WebAssembly.Instance(guest).exports;
    const api = new WebAssembly.Instance(adapter, {inner: {
        main: g.dense,
        memory: g.__mb_entry_memory_v1,
        reserve: g.__memobits_component_reserve,
        release: g.__memobits_component_release,
    }}).exports;
    const words = new Uint32Array(api.memory.buffer);
    return function measure(n) {
        const start = performance.now();
        for (let i = 0; i < 2000; i++) {
            const ptr = api.cabi_realloc(0, 0, 4, n * 12);
            words[(ptr >>> 2) + 3 * n - 1] = i;
            const result = api.main(ptr, n);
            const out = words[result >>> 2];
            if (words[(result >>> 2) + 1] !== n || words[(out >>> 2) + 3 * n - 1] !== i) {
                throw Error('incorrect round trip');
            }
            api['post-return'](result);
        }
        return (performance.now() - start) / 2;
    };
}

const variants = process.argv.slice(2).map(create);
assert.equal(variants.length, 2);
for (const rows of [1, 256, 2048]) {
    const samples = [[], []];
    for (let i = 0; i < 16; i++) {
        for (const k of i % 2 === 0 ? [0, 1] : [1, 0]) {
            const us = variants[k](rows);
            if (i >= 4) samples[k].push(us);
        }
    }
    const medianUs = samples.map(values => {
        values.sort((a, b) => a - b);
        return (values[5] + values[6]) / 2;
    });
    console.log(JSON.stringify({node:process.version, rows, medianUs}));
}
