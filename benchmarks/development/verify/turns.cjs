// Compare two inventory guests without including HTTP, timers or disk latency.
const assert = require("node:assert/strict");
const fs = require("node:fs");
const {performance} = require("node:perf_hooks");
const data = [12, 0, 30, 0];
const events = [[0,0,0,0], [50,1,0,0], [2,2,0,1], [2,3,0,0], [2,4,0,1]];
const denied = [...events.slice(0,2), [3,2,1,0]];

function driver(file) {
    const wasm = fs.readFileSync(file);
    let event, trace, reads, forwarded;
    const wire = {
        wire_kind:()=>event[0], wire_id:()=>event[1], wire_status:()=>event[2],
        wire_mode:()=>event[3], wire_len:()=>event[3] ? data.length : 0,
        wire_byte(i) { reads++; return data[i]; },
        wire_begin(...args) { if (trace) trace.push(args); },
        wire_forward(i,n) { forwarded += n; if (trace) trace.push(["copy", i,n]); },
        wire_push() { throw Error("unexpected message body"); }, wire_finish() {},
    };
    const {main} = new WebAssembly.Instance(new WebAssembly.Module(wasm), {"memobits:custom":wire}).exports;
    function replay(inputs, record) {
        trace = record ? [] : null;
        reads = forwarded = 0;
        let result;
        for (event of inputs) {
            result = main();
            if (trace) trace.push(result);
        }
        return record ? {result, trace, reads, forwarded} : result;
    }
    return {bytes: wasm.length, good:replay(events,true), denied:replay(denied,true), ns:[],
        measure() {
            const start = performance.now();
            let total = 0;
            for (let i=0; i<5000; i++) total += replay(events,false);
            const ns = (performance.now()-start)*1e6/(5000*events.length);
            assert.equal(total,42*5000);
            return ns;
        }};
}
const pair = process.argv.slice(2).map(driver);
assert.equal(pair.length,2);
assert.equal(pair[0].good.result,42);
assert.equal(pair[0].denied.result,-1);
for (const key of ["good","denied"]) assert.deepEqual(pair[0][key].trace,pair[1][key].trace);
for (let i=0; i<34; i++) {
    for (const app of (i%2 ? [...pair].reverse() : pair)) {
        const ns = app.measure();
        if (i>=3) app.ns.push(ns);
    }
}
for (const app of pair) {
    const values = app.ns.sort((a,b)=>a-b);
    console.log(JSON.stringify({...app, median:values[15],p95:values[29]}));
}
