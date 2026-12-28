import assert from "node:assert/strict";
import {execFileSync} from "node:child_process";
import {createHash} from "node:crypto";
import {mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync} from "node:fs";
import {tmpdir} from "node:os";
import {join, resolve} from "node:path";
import {fileURLToPath} from "node:url";
import {collection} from "./collections.mjs";
import {observe} from "./inspect.mjs";

const here = fileURLToPath(new URL(".", import.meta.url));
const source = path => readFileSync(join(here, path), "utf8");
const mb = resolve(process.argv[2]);
const root = mkdtempSync(join(tmpdir(), "mb-import-"));
const dependency = resolve(here, "../../../crates/memobits-core");
const parity = [];
const cases = [["import", source("src/main.mb")], ["labels", source("labels.mb")]];
if (process.argv.includes("--matrix")) {
    for (const kind of ["queue", "ring", "dense", "sparse", "linear", "hash", "collision"]) {
        for (const n of [8, 256]) for (const type of ["u32", "string"]) {
            cases.push([kind + "-" + n + "-" + type, collection(kind, n, type)]);
        }
    }
}

function run(name, text, fixed) {
    const allocator = fixed ? "fixed" : "growable";
    const pages = name === "import" ? 2 : 8;
    let manifest = source("project.toml")
        .replace('"../../../crates/memobits-core/portable"', JSON.stringify(join(dependency, "portable")))
        .replace("fixed_heap_pages = 2", fixed ? "fixed_heap_pages = " + pages : "")
        .replace('"fixed"', JSON.stringify(allocator));
    if (name === "labels") manifest += `
[dependencies.uc]
type = "source"
path = ${JSON.stringify(join(dependency, "unicode"))}
import = []
`;
    writeFileSync(join(root, "project.toml"), manifest);
    writeFileSync(join(root, "src/main.mb"), text);
    execFileSync(mb, ["build", "--core", "--strip", "--output", "case.wasm"], {cwd: root});
    const bytes = readFileSync(join(root, "case.wasm"));
    const mod = new WebAssembly.Module(bytes);
    const expected = name === "import" && !fixed ? 43 : 42;
    if (process.argv.includes("--parity")) {
        for (const engine of ["wasmi", "wasmtime"]) {
            const output = execFileSync(mb, ["run", "--engine", engine, "case.wasm", "--fuel", "1000000000"],
                {cwd: root, encoding: "utf8", timeout: 30000});
            assert.equal(output.trim(), "Result: i32(" + expected + ")");
        }
        parity.push({bytes, expected, name: name + "/" + allocator});
    }
    const timed = () => {
        const e = new WebAssembly.Instance(mod).exports;
        const start = performance.now();
        const result = e.main();
        const elapsed = performance.now() - start;
        assert.equal(result, expected);
        return elapsed;
    };
    for (let i = 0; i < 3; i++) timed();
    const samples = Array.from({length: 10}, timed).sort((a, b) => a - b);
    const metrics = observe(bytes, expected, fixed);
    const direct = [...text.matchAll(/List<(u8|u32)> = List::with_capacity\((\d+)\)/g)];
    console.log(JSON.stringify({name, allocator, node: process.version, result: expected,
        artifactBytes: bytes.length, sha256: createHash("sha256").update(bytes).digest("hex"),
        stackBytes: 1048576, fixedHeapPages: fixed ? pages : null,
        literalListBytes: direct.reduce((sum, [, type, size]) => sum + size * (type === "u8" ? 1 : 4), 0),
        dynamicBytes: null, ...metrics, samplesMs: samples, medianMs: (samples[4] + samples[5]) / 2}));
}

try {
    mkdirSync(join(root, "src"));
    for (const [name, text] of cases) for (const fixed of [true, false]) {
        if (!process.env.MB_DATA_FILTER || name.includes(process.env.MB_DATA_FILTER)) run(name, text, fixed);
    }
    if (process.argv.includes("--parity")) {
        assert(parity.length > 0);
        await (await import("./parity.mjs")).verify(parity);
    }
} finally { rmSync(root, {recursive: true, force: true}); }
