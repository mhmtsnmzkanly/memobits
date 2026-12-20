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
            if (!["index.html", "host.mjs", "pulse.wasm", "pulse.web.json"].includes(file)) {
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
        assert.deepEqual(errors, []);
        console.log(engine, "passed");
    } finally {
        await browser.close();
    }
}

(async () => {
    for (const engine of ["chromium", "firefox", "webkit"]) await check(engine);
})().catch(error => { console.error(error); process.exitCode = 1; });
