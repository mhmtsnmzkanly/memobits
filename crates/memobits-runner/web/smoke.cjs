const assert = require("node:assert/strict");
const path = require("node:path");
const playwright = require("playwright");

async function check(engine) {
    const browser = await playwright[engine].launch();
    try {
        const page = await browser.newPage();
        page.setDefaultTimeout(10000);
        const errors = [];
        page.on("pageerror", error => errors.push(error.message));
        await page.route("**/*", route => {
            const file = new URL(route.request().url()).pathname.slice(1);
            if (!["index.html", "host.mjs", "pulse.wasm", "pulse.web.json", "keys.html", "keys.mjs", "keys.wasm", "keys.web.json"].includes(file)) {
                return route.abort();
            }
            return route.fulfill({
                path: path.resolve("target/web", file),
                ...(file.endsWith(".mjs") ? {contentType: "text/javascript"} : {}),
            });
        });
        await page.goto("http://localhost/index.html");
        await page.waitForSelector("#log[data-state]");
        assert.equal(await page.locator("#log").textContent(),
            [1, 2, 3].map(i => `Host i32: 42\nFrame ${i} returned 42\n`).join(""));
        const raw = await page.evaluate(async () => {
            const {launch} = await import("./host.mjs");
            // (module (import "memobits:custom" "input" (func (result i32)))
            //         (export "main" (func 0)))
            const bytes = new Uint8Array([
                0, 97, 115, 109, 1, 0, 0, 0,
                1, 5, 1, 96, 0, 1, 127,
                2, 25, 1, 15, ...new TextEncoder().encode("memobits:custom"),
                5, ...new TextEncoder().encode("input"), 0, 0,
                7, 8, 1, 4, 109, 97, 105, 110, 0, 0,
            ]);
            const hash = new Uint8Array(await crypto.subtle.digest("SHA-256", bytes));
            const sha256 = Array.from(hash, n => n.toString(16).padStart(2, "0")).join("");
            let calls = 0;
            const custom = {input: () => ++calls};
            const meta = {required: [], optional: ["custom"], sha256};
            const denied = await launch(bytes, meta, {allow: [], custom});
            const granted = await launch(bytes, meta, {allow: ["custom"], custom});
            try {
                denied();
            } catch (error) {
                return [error.message, calls, granted(), granted()];
            }
        });
        assert.deepEqual(raw, ["denied custom", 0, 1, 2]);
        const results = await page.evaluate(async () => {
            const {launch, frames} = await import("./host.mjs");
            const data = await (await fetch("pulse.wasm")).arrayBuffer();
            const meta = await (await fetch("pulse.web.json")).json();
            const values = [];
            const allow = [];
            try {
                await launch(data, meta, {allow});
            } catch (error) {
                values.push(error.message);
            }
            for (const service of ["monotonic", "wall", "random", "console"]) {
                allow.push(service);
                const step = await launch(data, meta, {allow});
                values.push(step());
            }
            let output = "";
            const pending = launch(data, meta, {allow, write: s => output += s});
            allow.length = 0;
            const step = await pending;
            values.push(step(), output);
            let calls = 0;
            const stop = frames(() => ++calls, () => true, () => ++calls);
            stop();
            await new Promise(resolve => requestAnimationFrame(resolve));
            values.push(calls);
            new Uint8Array(data)[0] ^= 1;
            try {
                await launch(data, meta);
            } catch (error) {
                values.push(error.message);
            }
            return values;
        });
        assert.deepEqual(results, ["missing monotonic", 1, 2, 4, 4, 42,
            "Host i32: 42\n", 0, "artifact differs from build descriptor"]);
        await page.addInitScript(() => {
            // Use the real Web Audio graph with a deterministic, device-free sink.
            window.AudioContext = class extends OfflineAudioContext {
                constructor() {
                    super(1, 7200, 48000);
                    window.offline = this;
                }
                get currentTime() { return window.noteTime ?? 0; }
                async resume() {}
                async close() {}
            };
        });
        await page.goto("http://localhost/keys.html");
        const waitNote = hz => page.waitForFunction(value =>
            document.querySelector("output").value === value, hz ? hz + " Hz" : "Ready");
        await waitNote(0);
        const denied = await page.evaluate(async () => {
            const {launch} = await import("./host.mjs");
            const data = await (await fetch("keys.wasm")).arrayBuffer();
            const meta = await (await fetch("keys.web.json")).json();
            const silent = await launch(data, meta, {allow: ["custom"]});
            try {
                await launch(data, meta, {allow: ["custom"], custom: {input: () => 1}});
            } catch (error) {
                return [silent(), error.message];
            }
        });
        assert.deepEqual(denied, [0, "unsupported operation memobits:custom.paint"]);
        const pixel = () => page.evaluate(() =>
            Array.from(document.querySelector("canvas").getContext("2d").getImageData(64, 50, 1, 1).data));
        const idle = await pixel();
        await page.keyboard.down("a");
        await waitNote(262);
        assert.notDeepEqual(await pixel(), idle);
        await page.evaluate(() => { window.noteTime = 0.05; });
        await page.keyboard.up("a");
        await waitNote(0);
        const [peak, tail] = await page.evaluate(async () => {
            const buffer = await window.offline.startRendering();
            const samples = buffer.getChannelData(0);
            return [Math.max(...samples), Math.max(...samples.slice(-480).map(Math.abs))];
        });
        assert(peak > 0.07 && peak < 0.09, String(peak));
        assert(tail < 0.001, String(tail));
        await page.keyboard.down("a");
        await waitNote(262);
        await page.keyboard.down("g");
        await page.keyboard.up("a");
        await waitNote(440);
        await page.keyboard.up("g");
        await waitNote(0);

        assert.deepEqual(await pixel(), idle);
        const box = await page.locator("canvas").boundingBox();
        await page.mouse.move(box.x + box.width / 2, box.y + 50);
        await page.mouse.down();
        await waitNote(330);
        await page.mouse.up();
        await waitNote(0);
        await page.keyboard.down("s");
        await waitNote(294);
        await page.evaluate(() => window.dispatchEvent(new Event("blur")));
        await waitNote(0);
        await page.keyboard.up("s");
        assert.deepEqual(errors, []);
        console.log(engine, "passed");
    } finally {
        await browser.close();
    }
}

(async () => {
    for (const engine of (process.argv.slice(2).length ? process.argv.slice(2) : ["chromium", "firefox", "webkit"])) await check(engine);
})().catch(error => { console.error(error); process.exitCode = 1; });
