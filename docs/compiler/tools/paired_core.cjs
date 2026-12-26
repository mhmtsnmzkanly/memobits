// Compare trusted, import-free Core Wasm mains in one Chromium page.
const {chromium} = require("playwright");
const {readFileSync} = require("node:fs");
const {createHash} = require("node:crypto");

async function main() {
    const [before, after, expectedText] = process.argv.slice(2);
    const expected = Number(expectedText);
    if (!before || !after || expectedText === undefined || !Number.isInteger(expected) ||
        expected < -2147483648 || expected > 2147483647)
        throw Error("usage: paired_core.cjs before.wasm after.wasm EXPECTED_I32");
    const inputs = [before, after].map(path => {
        const bytes = readFileSync(path);
        return {path, size: bytes.length, sha256: createHash("sha256").update(bytes).digest("hex"),
            bytes: Array.from(bytes)};
    });
    const browser = await chromium.launch(process.env.CHROMIUM_PATH ?
        {executablePath: process.env.CHROMIUM_PATH} : {});
    try {
        const page = await browser.newPage();
        const measurements = await page.evaluate(async ({inputs, expected}) => {
            const runs = [], times = [[], []];
            for (const input of inputs) {
                const module = await WebAssembly.compile(new Uint8Array(input.bytes));
                if (WebAssembly.Module.imports(module).length) throw Error("imports unsupported");
                const instance = await WebAssembly.instantiate(module, {});
                const fn = instance.exports.main;
                if (typeof fn !== "function" || fn.length !== 0 || fn() !== expected)
                    throw Error("invalid main or result");
                runs.push(fn);
            }
            for (let round = 0; round < 3; round++) {
                for (const index of round % 2 ? [1, 0] : [0, 1]) {
                    for (let i = 0; i < 1000; i++)
                        if (runs[index]() !== expected) throw Error("warmup mismatch");
                }
            }
            for (let round = 0; round < 11; round++) {
                for (const index of round % 2 ? [1, 0] : [0, 1]) {
                    let sum = 0;
                    const start = performance.now();
                    for (let i = 0; i < 10000; i++) sum += runs[index]();
                    times[index].push(performance.now() - start);
                    if (sum !== expected * 10000) throw Error("measurement mismatch");
                }
            }
            return times.map(rawMs => {
                const sorted = rawMs.slice().sort((a, b) => a - b);
                return {rawMs, medianMs: sorted[5], minMs: sorted[0], maxMs: sorted[10]};
            });
        }, {inputs: inputs.map(({bytes}) => ({bytes})), expected});
        console.log(JSON.stringify({chromium: browser.version(), expected, warmupRounds: 3,
            warmupCallsPerRound: 1000, measuredRounds: 11, callsPerRound: 10000,
            artifacts: inputs.map(({path, size, sha256}, i) => ({path, size, sha256, ...measurements[i]}))}, null, 2));
    } finally { await browser.close(); }
}
main().catch(error => { console.error(error); process.exitCode = 1; });
