// Run: node shell.cjs <built-distribution>
// Requires Playwright and Chromium. All HTTP fixtures bind to loopback.
const assert = require("node:assert/strict");
const http = require("node:http");
const fs = require("node:fs");
const path = require("node:path");
const os = require("node:os");
const { chromium } = require("playwright");

const dist = process.argv[2] && path.resolve(process.argv[2]);
if (!dist || !fs.existsSync(path.join(dist, "app.wasm"))) {
    throw Error("Usage: node shell.cjs <built-distribution>");
}
const types = {
    ".html": "text/html",
    ".js": "text/javascript",
    ".mjs": "text/javascript",
    ".png": "image/png",
    ".json": "application/json",
    ".wasm": "application/wasm",
    ".webmanifest": "application/manifest+json",
};
const listen = (server) => new Promise((resolve) => server.listen(0, "127.0.0.1", resolve));
const origin = (server) => "http://127.0.0.1:" + server.address().port;
const stop = (server) => {
    server.closeAllConnections();
    server.close();
};

async function main() {
    let redirected = 0;
    const target = http.createServer((req, res) => {
        redirected++;
        res.end("unexpected");
    });
    await listen(target);
    const server = http.createServer((req, res) => {
        const name = new URL(req.url, "http://localhost").pathname.slice(1) || "index.html";
        if (name === "jump") {
            res.writeHead(302, { Location: origin(target) + "/never" }).end();
            return;
        }
        if (!/^[a-z0-9.-]+$/.test(name)) {
            res.writeHead(404).end();
            return;
        }
        const file = path.join(dist, name);
        if (!fs.existsSync(file) || !fs.statSync(file).isFile()) {
            res.writeHead(404).end();
            return;
        }
        res.writeHead(200, { "Content-Type": types[path.extname(name)] || "application/octet-stream" });
        res.end(fs.readFileSync(file));
    });
    await listen(server);
    let context;
    const profile = fs.mkdtempSync(path.join(os.tmpdir(), "memobits-shell-profile-"));
    try {
        context = await chromium.launchPersistentContext(profile, {
            viewport: { width: 1200, height: 670 },
            ...(process.env.CHROMIUM_PATH ? { executablePath: process.env.CHROMIUM_PATH } : {}),
        });
        const page = await context.newPage();
        page.setDefaultTimeout(10000);
        const errors = [];
        page.on("pageerror", (error) => errors.push(error.message));
        await page.goto(origin(server));
        await page.waitForFunction(() => navigator.serviceWorker.controller !== null);
        await page.getByText("Empty", { exact: true }).first().waitFor();

        const cdp = await context.newCDPSession(page);
        const result = await cdp.send("Page.getAppManifest");
        assert.deepEqual(
            result.errors.filter((e) => e.critical),
            [],
        );
        const manifest = JSON.parse(result.data);
        assert.equal(manifest.name, "Memobits Notebook");
        assert.equal(manifest.display, "standalone");
        assert.equal(new URL(manifest.start_url, result.url).origin, origin(server));
        assert.equal(new URL(manifest.scope, result.url).pathname, "/");
        assert.deepEqual(manifest.icons.map((icon) => icon.sizes).sort(), ["192x192", "512x512"]);
        for (const icon of manifest.icons) {
            const dimensions = await page.evaluate(async (src) => {
                const image = new Image();
                image.src = src;
                await image.decode();
                return [image.naturalWidth, image.naturalHeight];
            }, icon.src);
            const size = Number(icon.sizes.split("x")[0]);
            assert.deepEqual(dimensions, [size, size]);
        }
        assert.deepEqual((await cdp.send("Page.getInstallabilityErrors")).installabilityErrors, []);

        const security = await page.evaluate(async () => {
            const { createBroker } = await import("./broker.mjs");
            const events = [],
                denials = [];
            const listener = (event) => denials.push(event.effectiveDirective);
            document.addEventListener("securitypolicyviolation", listener);
            const root = document.createElement("div");
            document.body.append(root);
            const broker = createBroker(
                root,
                {
                    grants: ["ui", "ui.image", "media", "canvas", "canvas.image"],
                    images: { asset: "jump" },
                    media: { clip: "jump" },
                },
                (event) => events.push(event),
            );
            for (const [op, args, text] of [
                [15, [1, 0], "asset"],
                [230, [2, 0, 1], "clip"],
                [231, [2], ""],
                [200, [3, 0, 10, 10], ""],
                [206, [3, 0, 0], "asset"],
            ]) {
                broker.command({ op, args: [...args, ...Array(6 - args.length).fill(0)], text });
            }
            for (
                let i = 0;
                i < 100 && (!denials.includes("media-src") || !denials.includes("img-src"));
                i++
            )
                await new Promise((resolve) => setTimeout(resolve, 20));
            broker.close();
            root.remove();
            document.removeEventListener("securitypolicyviolation", listener);
            return { denials, events: events.map(({ kind, id, status }) => [kind, id, status]) };
        });
        assert.equal(redirected, 0, "CSP must block redirected resources");
        assert(security.denials.includes("media-src"));
        assert(security.denials.includes("img-src"));
        assert(security.events.some(([kind, id]) => kind === 41 && id === 3));

        const box = page.getByRole("textbox", { name: "Note 1" });
        const save = page.getByRole("button", { name: "Save note 1" });
        const boundary = "🌱".repeat(1024); // 4096 UTF-8 bytes
        await box.fill(boundary);
        await save.click();
        await page.getByText("Saved", { exact: true }).waitFor();
        await box.fill(boundary + "a"); // 4097 UTF-8 bytes
        await page.getByText("Note exceeds 4096 bytes", { exact: true }).waitFor();
        await save.click();
        await page.reload();
        await page.getByText("Loaded", { exact: true }).waitFor();
        assert.equal(await box.inputValue(), boundary, "oversized edit must not overwrite saved value");

        await box.fill("Unsaved draft");
        await page.getByText("Unsaved", { exact: true }).waitFor();
        await box.fill("😀".repeat(4097)); // 16388 UTF-8 bytes exceeds the UI event limit
        await page.getByText("Note exceeds 4096 bytes", { exact: true }).waitFor();
        await save.click();
        await save.waitFor({ state: "visible" });
        await page.waitForFunction(() => !document.querySelector("button")?.disabled);
        await page.reload();
        await page.getByText("Loaded", { exact: true }).waitFor();
        assert.equal(await box.inputValue(), boundary, "rejected input must not save a stale draft");

        // Abort exactly one real transaction per operation, then retry by hand.
        async function abortNext(operation) {
            await page.evaluate((op) => {
                const store = IDBObjectStore.prototype;
                const original = store[op];
                store[op] = function (...args) {
                    store[op] = original;
                    const request = original.apply(this, args);
                    this.transaction.abort();
                    return request;
                };
            }, operation);
        }
        const del = page.getByRole("button", { name: "Delete note 1" });
        await box.fill("Keep this draft");
        await page.getByText("Unsaved", { exact: true }).waitFor();
        await abortNext("put");
        await save.click();
        await page.getByText("Save failed", { exact: true }).waitFor();
        assert.equal(await box.inputValue(), "Keep this draft");
        await save.click();
        await page.getByText("Saved", { exact: true }).waitFor();
        await box.fill("Still editing");
        await abortNext("delete");
        await del.click();
        await page.getByText("Delete failed", { exact: true }).waitFor();
        assert.equal(await box.inputValue(), "Still editing");
        await page.reload();
        await page.getByText("Loaded", { exact: true }).waitFor();
        assert.equal(await box.inputValue(), "Keep this draft");
        await del.click();
        await page.getByText("Deleted", { exact: true }).waitFor();
        assert.equal(await box.inputValue(), "");

        const notes = [
            "Kullanıcı arayüzü\nFormlar ve klavye olayları",
            "Çevrimdışı çalışma\nIndexedDB ile kalıcı kayıt",
            "Görsel testler\nCanvas 2D ve WebGL2",
        ];
        for (let i = 0; i < notes.length; i++) {
            const name = "Note " + (i + 1);
            await page.getByRole("textbox", { name }).fill(notes[i]);
            await page.getByRole("button", { name: "Save note " + (i + 1) }).click();
            await page.getByText("Saved", { exact: true }).nth(i).waitFor();
        }
        await page.reload();
        await page.getByText("Loaded", { exact: true }).nth(2).waitFor();
        assert.deepEqual(
            await page.locator("textarea").evaluateAll((elements) => elements.map((e) => e.value)),
            notes,
        );
        await page.setViewportSize({ width: 375, height: 800 });
        assert(
            await page.evaluate(() => document.body.scrollWidth <= innerWidth),
            "mobile horizontal overflow",
        );
        assert.deepEqual(errors, []);
        console.log("Shell, installability, CSP, UTF-8 limits, persistence and mobile checks passed");
    } finally {
        await context?.close();
        stop(server);
        stop(target);
        fs.rmSync(profile, { recursive: true, force: true });
    }
}
main().catch((error) => {
    console.error(error);
    process.exitCode = 1;
});
