// Exercise the same preview command that a new user runs from an extracted ZIP.
const { chromium } = require("playwright");
const { spawn } = require("node:child_process");
const { once } = require("node:events");
const { createInterface } = require("node:readline");
const assert = require("node:assert/strict");

async function preview(mb, site) {
    const server = spawn(mb, ["serve", site, "--port", "0"], { stdio: ["ignore", "pipe", "inherit"] });
    const lines = createInterface({ input: server.stdout });
    const closed = once(server, "close");
    let browser;
    try {
        const origin = await Promise.race([
            once(lines, "line").then(([line]) => line),
            closed.then(() => { throw Error("Preview exited before printing its address"); }),
            new Promise((_, reject) => setTimeout(() => reject(Error("Preview startup timeout")), 15000).unref()),
        ]);
        assert.match(origin, /^http:\/\/127\.0\.0\.1:\d+\/$/);
        browser = await chromium.launch();
        const page = await browser.newPage();
        page.setDefaultTimeout(15000);
        await page.goto(origin);
        await page.getByText("Empty", { exact: true }).first().waitFor();
        const note = page.getByRole("textbox", { name: "Note 1" });
        await note.fill("İstanbul 🌱");
        await page.getByText("Unsaved", { exact: true }).waitFor();
        await page.getByRole("button", { name: "Save note 1" }).click();
        await page.getByText("Saved", { exact: true }).waitFor();
        await page.reload();
        await page.getByText("Loaded", { exact: true }).waitFor();
        assert.equal(await note.inputValue(), "İstanbul 🌱");
        console.log("Installed mb serve: UTF-8 note survived reload in Chromium", browser.version());
    } finally {
        lines.close();
        server.kill();
        if (browser) await browser.close();
        await closed;
    }
}

preview(...process.argv.slice(2)).catch(error => {
    console.error(error);
    process.exitCode = 1;
});
