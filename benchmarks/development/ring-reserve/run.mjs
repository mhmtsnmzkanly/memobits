import assert from "node:assert/strict";
import {execFileSync} from "node:child_process";
import {cpSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync} from "node:fs";
import {tmpdir} from "node:os";
import {join, resolve} from "node:path";
import {fileURLToPath} from "node:url";

const here = fileURLToPath(new URL(".", import.meta.url));
const root = resolve(here, "../../..");
const [compiler, revision, output] = process.argv.slice(2);
assert(compiler && revision, "Usage: node run.mjs /path/to/mb baseline-revision [existing-pair-directory]");
const mb = resolve(compiler);
const portable = "crates/memobits-core/portable";
const ring = portable + "/src/ring.mb";
const previous = execFileSync("git", ["show", revision + ":" + ring], {cwd: root});
assert(!previous.equals(readFileSync(join(root, ring))), "Baseline and candidate are identical");
const temp = mkdtempSync(join(tmpdir(), "ring-reserve-"));

function build(label) {
    const cwd = join(temp, label, "benchmarks/development/ring-reserve");
    mkdirSync(cwd, {recursive: true});
    cpSync(join(here, "src"), join(cwd, "src"), {recursive: true});
    cpSync(join(here, "project.toml"), join(cwd, "project.toml"));
    const dep = join(temp, label, portable);
    cpSync(join(root, portable, "src"), join(dep, "src"), {recursive: true});
    cpSync(join(root, portable, "project.toml"), join(dep, "project.toml"));
    if (label === "before") writeFileSync(join(temp, label, ring), previous);
    execFileSync(mb, ["build", "--core", "--strip", "--output", "app.wasm"], {cwd});
    const bytes = readFileSync(join(cwd, "app.wasm"));
    if (output) writeFileSync(join(output, label + ".wasm"), bytes, {flag: "wx"});
    return {label, bytes: bytes.length, module: new WebAssembly.Module(bytes), samplesMs: []};
}

try {
    const pair = [build("before"), build("after")];
    for (let i = 0; i < 26; i++) {
        for (const item of pair) {
            const {main} = new WebAssembly.Instance(item.module).exports;
            const start = performance.now();
            const result = main();
            const ms = performance.now() - start;
            assert.equal(result, 42);
            if (i >= 5) item.samplesMs.push(ms);
        }
        pair.reverse();
    }
    for (const {label, bytes, samplesMs} of pair) {
        const medianMs = [...samplesMs].sort((a,b) => a-b)[10];
        console.log(JSON.stringify({label, revision, node: process.version, bytes, medianMs, samplesMs}));
    }
} finally {
    rmSync(temp, {recursive: true, force: true});
}
