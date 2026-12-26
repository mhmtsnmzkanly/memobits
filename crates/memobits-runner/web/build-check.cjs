// Verify the actual outputs of build.sh before running browser tests.
const assert = require("node:assert/strict");
const {createHash} = require("node:crypto");
const {readFileSync} = require("node:fs");

async function main() {
    for (const guest of ["pulse", "keys"]) {
        const bytes = readFileSync(`target/web/${guest}.wasm`);
        const descriptor = JSON.parse(readFileSync(`target/web/${guest}.web.json`, "utf8"));
        assert.deepEqual(bytes.subarray(0, 8), Buffer.from([0, 97, 115, 109, 1, 0, 0, 0]));
        assert.equal(createHash("sha256").update(bytes).digest("hex"), descriptor.sha256);
        const module = await WebAssembly.compile(bytes);
        assert(WebAssembly.Module.exports(module).some(item => item.name === "main" && item.kind === "function"));
        console.log(guest, descriptor.sha256);
    }
}
main().catch(error => { console.error(error); process.exitCode = 1; });
