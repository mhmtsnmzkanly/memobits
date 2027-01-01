// Verify a whole frame across the trusted list adapter, CLI and browser.
import assert from "node:assert/strict";
import {execFileSync} from "node:child_process";
import {createHash} from "node:crypto";
import {mkdtempSync, readFileSync, rmSync, writeFileSync} from "node:fs";
import {createRequire} from "node:module";
import {tmpdir} from "node:os";
import {join} from "node:path";
import {fileURLToPath} from "node:url";
import {openListSession} from "../../../crates/memobits-runner/web/list-session.mjs";

const {chromium} = createRequire(import.meta.url)("playwright");
const root = fileURLToPath(new URL("../../../", import.meta.url));
const temp = mkdtempSync(join(tmpdir(), "mb-frame-"));
const mb = process.env.MEMOBITS_MB || "mb";
const sha = bytes => createHash("sha256").update(bytes).digest("hex");
const invoke = (args, input) => execFileSync(mb, args, {cwd:root, input, timeout:90000});
function build(project, lib) {
    const path = join(temp, lib ? "scene.wasm" : "png.wasm");
    invoke(["build", "--core", ...(lib ? ["--lib"] : []), "--project",
        "examples/" + project + "/project.toml", "--output", path]);
    return path;
}

let browser, session;
try {
    const scene = readFileSync(build("apps/cpu-raster", true));
    const codec = build("data/png-tool", false);
    session = await openListSession(scene);
    session.start("start");
    const initial = session.stats();
    const capture = turn => {
        session.step("frame", turn);
        const words = session.snapshot(0, 320 * 200);
        const raw = Buffer.alloc(8 + words.length * 4);
        raw.writeUInt32BE(320);
        raw.writeUInt32BE(200, 4);
        words.forEach((v,i) => raw.writeUInt32LE(v, 8 + 4*i));
        return raw;
    };
    const raw = capture(38);
    assert.notDeepEqual(sha(raw), sha(capture(102)));
    assert.equal(sha(raw), sha(capture(294)));
    const last = session.stats();
    assert.equal(initial.pages, last.pages);
    assert.equal(last.bytesRead - initial.bytesRead, 3 * 320 * 200 * 4);
    const convert = (engine, operation, input) => invoke(["run", codec, "--engine", engine,
        "--fuel", "3000000000", "--allow", "console,args", "--exit-code", "--", operation], input);
    const png = convert("wasmtime", "encode", raw);
    assert.deepEqual(convert("wasmi", "decode", png), raw);
    browser = await chromium.launch();
    const page = await browser.newPage();
    const actual = await page.evaluate(async base64 => {
        const bytes = Uint8Array.from(atob(base64), c => c.charCodeAt(0));
        const image = await createImageBitmap(new Blob([bytes], {type:"image/png"}));
        try {
            const {width, height} = image;
            const ctx = new OffscreenCanvas(width, height).getContext("2d");
            ctx.drawImage(image, 0, 0);
            const pixels = ctx.getImageData(0, 0, width, height).data;
            let binary = "";
            for (const byte of pixels) binary += String.fromCharCode(byte);
            return {width, height, pixels:btoa(binary)};
        } finally { image.close(); }
    }, png.toString("base64"));
    assert.equal(actual.width, 320);
    assert.equal(actual.height, 200);
    assert.deepEqual(Buffer.from(actual.pixels, "base64"), raw.subarray(8));
    if (process.argv[2]) writeFileSync(process.argv[2], png, {flag:"wx"});
    console.log(JSON.stringify({chromium:browser.version(), scene:sha(scene),
        codec:sha(readFileSync(codec)), rgba:sha(raw.subarray(8)), png:sha(png),
        pngBytes:png.length, initial, last}));
} finally {
    session?.close();
    await browser?.close();
    rmSync(temp, {recursive:true});
}
