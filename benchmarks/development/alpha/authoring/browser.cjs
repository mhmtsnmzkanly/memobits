// Black-box acceptance checks for the two notebook tasks.
"use strict";
const assert = require("node:assert/strict");
const {chromium} = require("playwright");

async function main(mode, address) {
    assert(["ui", "recovery"].includes(mode), "use ui or recovery");
    const url = new URL(address);
    assert(url.protocol === "http:" && url.hostname === "127.0.0.1" &&
        url.port && url.href === url.origin + "/", "use the exact loopback preview URL");
    const browser = await chromium.launch();
    try {
        const context = await browser.newContext({serviceWorkers: "block"});
        const errors = [];
        await context.route("**/*", route => {
            if (new URL(route.request().url()).origin === url.origin) return route.continue();
            errors.push("request outside preview");
            return route.abort();
        });
        const page = await context.newPage();
        page.setDefaultTimeout(10000);
        page.on("pageerror", e => errors.push(e.message));
        await page.goto(url.href);
        const text = value => page.getByText(value, {exact: true}).waitFor();
        const note = page.getByRole("textbox", {name: "Note 1", exact: true});
        const save = page.getByRole("button", {name: "Keep note 1", exact: true});
        await text("Shift log");
        for (const name of ["Note 1", "Note 2", "Note 3"])
            await page.getByRole("textbox", {name, exact: true}).waitFor();
        for (const name of ["Save note 2", "Save note 3", "Delete note 1", "Delete note 2", "Delete note 3"])
            await page.getByRole("button", {name, exact: true}).waitFor();

        async function update(value) {
            await note.fill(value);
            await text("Unsaved");
            await save.click();
            await text("Saved");
        }
        async function reload(value) {
            await page.reload();
            await text("Loaded");
            assert.equal(await note.inputValue(), value);
        }
        await update("Morning shift");
        await reload("Morning shift");
        if (mode === "recovery") {
            await note.fill("x".repeat(4097));
            await text("Note exceeds 4096 bytes");
            await save.evaluate(button => {
                const observer = new MutationObserver(records => {
                    if (records.some(r => r.oldValue !== null) && !button.disabled) {
                        window.saveSettled = true;
                        observer.disconnect();
                    }
                });
                observer.observe(button, {attributes: true, attributeFilter: ["disabled"], attributeOldValue: true});
            });
            await save.click();
            // The old warning can remain visible throughout the save attempt.
            // Confirm the action ran and finished before checking persistence.
            await page.waitForFunction(() => window.saveSettled === true);
            await text("Note exceeds 4096 bytes");
            await reload("Morning shift");
            await update("Evening shift");
            await reload("Evening shift");
        }
        assert.deepEqual(errors, []);
        console.log(JSON.stringify({mode, chromium: browser.version(), passed: true}));
    } finally {
        await browser.close();
    }
}

main(...process.argv.slice(2)).catch(error => { console.error(error); process.exitCode = 1; });
