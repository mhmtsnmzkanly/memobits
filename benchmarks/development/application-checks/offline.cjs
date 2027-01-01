// Run via run.py against a fresh packaged notebook on loopback.
const { chromium } = require("playwright");
const assert = require("node:assert/strict");

async function verify(browser) {
    const context = await browser.newContext();
    const url = "http://127.0.0.1:" + process.argv[2] + "/index.html";
    const box = page => page.getByRole("textbox", { name: "Note 1" });
    const save = page => page.getByRole("button", { name: "Save note 1" });
    const status = (page, message) => page.getByText(message, { exact: true }).first().waitFor();
    const errors = [];
    let workers = 0;
    async function open(expected) {
        const page = await context.newPage();
        page.on("pageerror", e => errors.push(e.message));
        page.on("worker", () => workers++);
        await page.goto(url);
        await box(page).waitFor();
        if (expected !== undefined) {
            await status(page, "Loaded");
            assert.equal(await box(page).inputValue(), expected);
        }
        return page;
    }
    async function commit(page, text) {
        await box(page).fill(text);
        await status(page, "Unsaved");
        await save(page).press("Enter");
        await status(page, "Saved");
    }
    const a = await open();
    await commit(a, "İ ı e\u0301 👩‍💻");
    await a.waitForFunction(() => !!navigator.serviceWorker.controller);
    const b = await open("İ ı e\u0301 👩‍💻");
    await context.setOffline(true);
    await commit(a, "First offline change");
    assert.equal(await box(b).inputValue(), "İ ı e\u0301 👩‍💻");
    await commit(b, "Second offline change");
    await a.close();
    await b.close();
    const c = await open("Second offline change");
    const boundary = "🌱".repeat(1024);
    await commit(c, boundary);
    await box(c).fill(boundary + "!");
    await status(c, "Note exceeds 4096 bytes");
    await save(c).click();
    await c.close();
    const d = await open(boundary);
    await d.evaluate(() => {
        const store = IDBObjectStore.prototype;
        const put = store.put;
        store.put = function (...args) {
            store.put = put;
            throw new DOMException("Synthetic quota failure", "QuotaExceededError");
        };
    });
    await box(d).fill("Keep draft");
    await status(d, "Unsaved");
    await save(d).click();
    await status(d, "Save failed");
    assert.equal(await box(d).inputValue(), "Keep draft");
    await d.close();
    await open(boundary);
    assert.ok(workers >= 5);
    assert.deepEqual(errors, []);
    console.log("Offline notebook passed. Two stale tabs use last completed write. Quota exception injected.");
}

(async () => {
    const browser = await chromium.launch();
    try {
        await verify(browser);
    } finally {
        await browser.close();
    }
})().catch(error => { console.error(error); process.exitCode = 1; });
