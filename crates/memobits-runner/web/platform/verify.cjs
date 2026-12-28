// Run with node verify.cjs PLATFORM_DIST PROBE_DIST and Playwright installed.
const { chromium } = require("playwright");
const http = require("node:http"),
    fs = require("node:fs"),
    path = require("node:path");
const assert = require("node:assert/strict");
const [platformArg, probeArg] = process.argv.slice(2);
if (!platformArg || !probeArg) throw Error("usage: verify.cjs PLATFORM_DIST PROBE_DIST");
const root = fs.realpathSync(platformArg),
    probe = fs.realpathSync(probeArg);
const types = {
    ".mjs": "text/javascript",
    ".js": "text/javascript",
    ".html": "text/html",
    ".json": "application/json",
    ".wasm": "application/wasm",
    ".css": "text/css",
    ".svg": "image/svg+xml",
    ".png": "image/png",
    ".txt": "text/plain",
    ".webmanifest": "application/manifest+json",
};
const extra = {
    "probe.wasm": "app.wasm",
    "probe.web.json": "app.web.json",
    "probe-policy.json": "policy.json",
};
const server = http.createServer((req, res) => {
    const name = new URL(req.url, "http://localhost").pathname.slice(1);
    if (name === "" || name === "test.html")
        return res.writeHead(200, { "content-type": "text/html" }).end("<!doctype html><main></main>");
    if (!/^[a-zA-Z0-9_.-]+$/.test(name)) return res.writeHead(404).end();
    const dir = Object.hasOwn(extra, name) ? probe : root;
    const file =
        name === "probe-policy.json"
            ? path.join(__dirname, "probe", "policy.json")
            : path.join(dir, extra[name] ?? name);
    try {
        const real = fs.realpathSync(file);
        if ((name !== "probe-policy.json" && path.dirname(real) !== dir) || !fs.statSync(real).isFile())
            throw Error();
        res.writeHead(200, {
            "content-type": types[path.extname(real)] ?? "application/octet-stream",
            "cache-control": "no-cache",
        }).end(fs.readFileSync(real));
    } catch {
        res.writeHead(404).end();
    }
});
(async () => {
    await new Promise((resolve) => server.listen(0, "127.0.0.1", resolve));
    const base = "http://127.0.0.1:" + server.address().port;
    const browser = await chromium.launch({
        args: [
            "--enable-unsafe-swiftshader",
            "--enable-unsafe-webgpu",
            "--use-angle=swiftshader",
            "--use-fake-device-for-media-stream",
            "--use-fake-ui-for-media-stream",
        ],
    });
    async function context() {
        const c = await browser.newContext();
        await c.route("**/*", (route) => {
            const url = new URL(route.request().url());
            return url.protocol === "http:" && url.hostname === "127.0.0.1"
                ? route.continue()
                : route.abort();
        });
        return c;
    }
    try {
        for (const suite of ["notebook", "ui", "services", "security", "graphics", "system", "advanced", "probe"]) {
            const c = await context(),
                page = await c.newPage(),
                errors = [];
            page.on("pageerror", (e) => errors.push(e.message));
            try {
                await page.goto(base + "/test.html");
                // Suites that resolve modules relative to the origin expect the root URL.
                await require("./" + suite + ".cjs")({ page, base: base + "/", assert });
                assert.deepEqual(errors, []);
                console.log(suite, "passed", browser.version());
            } finally {
                await c.close();
            }
        }
        const c = await context(),
            page = await c.newPage(),
            errors = [];
        let workers = 0;
        page.on("worker", () => workers++);
        page.on("pageerror", (e) => errors.push(e.message));
        try {
            await page.goto(base + "/index.html");
            await page.getByRole("textbox", { name: "Note 1" }).waitFor();
            assert.ok(workers > 0, "packaged app must start a dedicated Worker");
            const note = page.getByRole("textbox", { name: "Note 1" });
            const save = page.getByRole("button", { name: "Save note 1" });
            const del = page.getByRole("button", { name: "Delete note 1" });
            await note.fill("Chromium café 😀");
            await save.click();
            await page.waitForFunction(() =>
                document.querySelector("#app").textContent.includes("Saved"),
            );
            await page.evaluate(async () => {
                await Promise.race([
                    navigator.serviceWorker.ready,
                    new Promise((_, reject) =>
                        setTimeout(() => reject(Error("service worker readiness timed out")), 15000),
                    ),
                ]);
            });
            if (!(await page.evaluate(() => !!navigator.serviceWorker.controller))) await page.reload();
            await page.waitForFunction(() => !!navigator.serviceWorker.controller);
            await c.setOffline(true);
            await page.reload();
            await page.waitForFunction(() => {
                const n = document.querySelector('[aria-label="Note 1"]');
                return n?.parentElement?.textContent.includes("Loaded") && !!n.value;
            });
            assert.equal(await note.inputValue(), "Chromium café 😀");
            await note.fill("Edited offline");
            await save.click();
            await page.waitForFunction(() =>
                document.querySelector("#app").textContent.includes("Saved"),
            );
            await page.reload();
            await page.waitForFunction(() => {
                const n = document.querySelector('[aria-label="Note 1"]');
                return n?.parentElement?.textContent.includes("Loaded") && !!n.value;
            });
            assert.equal(await note.inputValue(), "Edited offline");
            await del.click();
            await page.waitForFunction(() =>
                document.querySelector("#app").textContent.includes("Deleted"),
            );
            await page.reload();
            await page.waitForFunction(() => {
                const n = document.querySelector('[aria-label="Note 1"]');
                return n?.parentElement?.textContent.includes("Empty") && n.value === "";
            });
            assert.equal(await note.inputValue(), "");
            assert.deepEqual(errors, []);
            console.log("packaged Worker, offline reload and persistence passed");
        } finally {
            await c.close();
        }
        const trusted = await context(),
            tp = await trusted.newPage();
        try {
            await tp.goto(base + "/test.html");
            const result = await tp.evaluate(async () => {
                const { start } = await import("./session.mjs");
                const bytes = await (await fetch("./app.wasm")).arrayBuffer();
                const descriptor = await (await fetch("./app.web.json")).json();
                const policy = await (await fetch("./policy.json")).json();
                const hash = [...new Uint8Array(await crypto.subtle.digest("SHA-256", bytes))]
                    .map((b) => b.toString(16).padStart(2, "0"))
                    .join("");
                const results = [];
                const app = await start(bytes, descriptor, document.createElement("div"), policy, {
                    worker: false,
                    onResult: (r) => results.push(r),
                });
                for (let i = 0; !results.length && i < 200; i++)
                    await new Promise((r) => setTimeout(r, 10));
                app.close();
                return { hash, expected: descriptor.sha256, results };
            });
            assert.equal(result.hash, result.expected);
            assert.ok(result.results.length > 0, "trusted direct startup");
            console.log("trusted direct startup and artifact digest passed");
        } finally {
            await trusted.close();
        }
    } finally {
        await browser.close();
        server.closeAllConnections();
        server.close();
    }
})().catch((e) => {
    console.error(e);
    server.closeAllConnections();
    server.close();
    process.exitCode = 1;
});
