import {readFileSync} from "node:fs";
import assert from "node:assert/strict";
import {openCompiler} from "./target/site/runtime.mjs";

const inputs = JSON.parse(readFileSync(0, "utf8"));
const compiler = await openCompiler(readFileSync("target/site/compiler.wasm"));
try {
    let emitted = 0;
    for (const [bytes, status, value] of inputs) {
        const source = Uint8Array.from(bytes);
        const label = Buffer.from(source.slice(0, 80)).toString("utf8");
        const result = await compiler.run(source);
        assert.equal(result.status, status, label);
        assert.equal(status ? result.offset : result.value, value, label);
        if (status) continue;
        const second = await compiler.run(source);
        assert.deepEqual(result.wasm, second.wasm, label);
        ++emitted;
    }
    console.log("Node", inputs.length, "cases passed,", emitted, "deterministic Wasm programs");
} finally { compiler.close(); }
