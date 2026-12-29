// Browser acceptance only. The built application needs no custom script.
const assert = require("node:assert/strict");
const { spawn } = require("node:child_process");
const { once } = require("node:events");
const { createInterface } = require("node:readline");
const { chromium } = require("playwright");

async function check(mb, site) {
    const server = spawn(mb, ["serve", site, "--port", "0"], { stdio: ["ignore", "pipe", "inherit"] });
    const closed = once(server, "close");
    const lines = createInterface({ input: server.stdout });
    let browser, page;
    try {
        const origin = await Promise.race([
            once(lines, "line").then(([line]) => line),
            closed.then(() => { throw Error("preview exited"); }),
            new Promise((_, reject) => setTimeout(() => reject(Error("preview timeout")), 15000).unref()),
        ]);
        assert.match(origin, /^http:\/\/127\.0\.0\.1:\d+\/$/);
        browser = await chromium.launch();
        const context = await browser.newContext({ viewport: { width: 1050, height: 800 } });
        page = await context.newPage();
        const errors = [];
        page.on("pageerror", e => errors.push(e.message));
        page.setDefaultTimeout(10000);
        const apply = page.getByRole("button", {name: "Apply"});
        const ready = () => page.getByText("Ready. Changes save in this browser.").waitFor();
        const see = text => page.getByText(text, {exact: true}).first().waitFor();
        async function act(op, slot, expected, saved = true) {
            await page.getByRole("combobox", {name:"Operation"}).selectOption(String(op));
            await page.getByRole("combobox", {name:"Slot"}).selectOption(String(slot));
            await apply.click();
            await see(expected);
            if (saved) await see("Saved locally.");
            assert.ok(await apply.isEnabled());
        }
        const record = replace => page.evaluate(replace => new Promise((ok, fail) => {
            const open = indexedDB.open("memobits:dispatch-desk");
            open.onerror = () => fail(open.error);
            open.onsuccess = () => {
                const db = open.result;
                const tx = db.transaction("values", replace ? "readwrite" : "readonly");
                const store = tx.objectStore("values");
                const old = store.get(1);
                if (replace) store.put(new TextEncoder().encode("damaged"), 1);
                tx.oncomplete = () => {
                    db.close();
                    ok(old.result === undefined ? null : new TextDecoder().decode(old.result));
                };
                tx.onabort = () => { db.close(); fail(tx.error); };
            };
        }), replace);
        // Abort only the first board save, after the real put has been
        // queued. Init scripts run again on reload, so remember the fault
        // for this tab and restore the native method before the retry.
        await page.addInitScript(() => {
            if (sessionStorage.getItem("dispatch-save-aborted")) return;
            const put = IDBObjectStore.prototype.put;
            IDBObjectStore.prototype.put = function (...args) {
                const request = put.apply(this, args);
                if (this.transaction.db.name === "memobits:dispatch-desk" &&
                    this.name === "values" && args[1] === 1) {
                    IDBObjectStore.prototype.put = put;
                    this.transaction.abort();
                    sessionStorage.setItem("dispatch-save-aborted", "1");
                }
                return request;
            };
        });
        await page.goto(origin);
        await ready();
        assert.deepEqual(page.workers().map(w => w.url()), [origin + "worker.mjs"]);
        await page.waitForFunction(() => !!navigator.serviceWorker.controller);
        await act(1, 1, "Save failed. Check browser storage and retry.", false);
        assert.equal(await page.evaluate(() => sessionStorage.getItem("dispatch-save-aborted")), "1");
        assert.equal(await record(false), null);
        assert.equal(await page.getByText("#0001 North", {exact: true}).count(), 0);
        // Retry the same selections without a reload. Only the successful
        // write can allocate ticket 1 and publish it on the board.
        await apply.click();
        await see("Saved locally.");
        await see("#0001 North");
        assert.ok(await apply.isEnabled());
        assert.equal((await record(false)).length, 51);
        await page.reload();
        await ready();
        await see("#0001 North");
        await act(2, 2, "#0002 South");
        await act(3, 2, "Next up · Slot 2");
        await act(4, 2, "Dock A · #0002");
        await act(4, 1, "Dock occupied. Choose another dock.", false);
        await page.reload();
        await ready();
        await see("Dock A · #0002");
        await see("RUSH");
        await page.setViewportSize({ width: 390, height: 844 });
        await context.setOffline(true);
        await page.reload();
        await ready();
        await see("Dock A · #0002");
        assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth));
        await act(6, 2, "Dock A · Open");
        await act(5, 2, "Dock B · #0002");
        await act(7, 2, "1 / 6 active · 1 completed · 0 cancelled");
        await act(8, 1, "0 / 6 active · 1 completed · 1 cancelled");
        await act(1, 1, "#0003 North");
        await context.setOffline(false);
        // A malformed snapshot must stay untouched. Do not edit persistent
        // storage outside this fresh, temporary Playwright context.
        assert.equal((await record(true)).length, 51);
        await page.reload();
        await see("Invalid saved board. Editing disabled to protect the data.");
        assert.ok(await apply.isDisabled());
        assert.equal(await record(false), "damaged");
        assert.deepEqual(errors, []);
        console.log("Dispatch Desk passed save retry, desktop, mobile, offline, conflicts and corrupt storage", browser.version());
    } catch (error) {
        if (page) console.error(await page.locator("body").innerText().catch(() => "no page"));
        throw error;
    } finally {
        lines.close();
        server.kill();
        await browser?.close();
        await closed;
    }
}
check(...process.argv.slice(2)).catch(e => {console.error(e); process.exitCode = 1;});
