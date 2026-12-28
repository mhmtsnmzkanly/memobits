// Real guest checks. Only loopback origins are involved.
const { chromium } = require("playwright");
const assert = require("node:assert/strict");
const [mode, base, expected, count] = process.argv.slice(2);
(async () => {
    // Chromium Headless Shell exposes SyncManager but disables registration.
    const browser = await chromium.launch(mode === "bulletin" ? {channel:"chromium"} : {});
    try {
        const page = await browser.newPage();
        const errors = [];
        page.on("pageerror", error => errors.push(error.message));
        await page.route("**/*", route => {
            const u = new URL(route.request().url());
            return u.protocol === "http:" && u.hostname === "127.0.0.1"
                ? route.continue() : route.abort();
        });
        const requests = [];
        page.on("request", request => {
            if (["/stock", "/stock.txt"].includes(new URL(request.url()).pathname))
                requests.push(request.url());
        });
        if (mode === "stock" || mode.startsWith("stock-") || mode === "stream" || mode === "csv") {
            await page.goto(base + "blank.html");
            for (const worker of [false, true]) {
                const result = await page.evaluate(async ({worker, denied}) => {
                    const { start } = await import("./session.mjs");
                    const bytes = await (await fetch("./app.wasm")).arrayBuffer();
                    const digest = Array.from(new Uint8Array(await crypto.subtle.digest("SHA-256", bytes)),
                        v => v.toString(16).padStart(2, "0")).join("");
                    const descriptor = await (await fetch("./app.web.json")).json();
                    const policy = await (await fetch("./policy.json")).json();
                    if (denied) policy.grants = policy.grants.filter(g => g !== "network");
                    let resolve, reject;
                    const finished = new Promise((ok, fail) => {resolve = ok; reject = fail;});
                    const timer = setTimeout(() => reject(Error("guest timed out")), 10000);
                    const results = [];
                    const app = await start(bytes, descriptor, document.body, policy, {
                        worker, onError: reject, onResult(n) {
                            results.push(n);
                            if (n !== 0) resolve();
                        }
                    });
                    try {
                        await finished;
                        app.close();
                        return {digest, results, stats: app.stats()};
                    } finally {
                        clearTimeout(timer);
                        app.close();
                    }
                }, {worker, denied: mode === "stock-denied"});
                assert.equal(result.digest, expected);
                assert.equal(result.stats.closed, true);
                assert.equal(result.stats.handles, 0);
                assert.equal(result.stats.queued, 0);
                assert.equal(result.stats.turns, result.results.length);
                if (mode === "stock") assert.deepEqual(result.results, [0, 0, 0, 0, 42]);
                else if (mode === "stock-zero") assert.deepEqual(result.results, [0, 0, 0, 0, 131069]);
                else if (mode === "stock-denied") {
                    assert.deepEqual(result.results, [0, 0, -1]);
                    assert.deepEqual(requests, []);
                } else if (mode.startsWith("stock-")) {
                    assert.deepEqual(result.results, [0, 0, Number(count)]);
                } else assert.equal(result.results.at(-1), Number(count));
                console.log(worker ? "worker" : "page", result.digest, result.results);
            }
        } else if (mode === "devices") {
            await page.context().grantPermissions(["geolocation"], {origin:base});
            await page.context().setGeolocation({latitude:41.1, longitude:29.1, accuracy:10});
            await page.goto(base);
            const click = name => page.getByRole("button", {name, exact:true}).click();
            await click("Location");
            await page.getByText(/"latitude":41.1/).waitFor({timeout:5000});
            await click("Gamepad");
            await page.getByText("Device operation failed or denied").waitFor({timeout:5000});
            for (const name of ["Read serial","Read USB","Read Bluetooth","Stop screen"]) {
                await click(name);
                await page.getByText("Command rejected").waitFor({timeout:5000});
                await click("Location");
                await page.getByText(/"latitude":41.1/).waitFor({timeout:5000});
            }
            console.log("Diagnostics guest, simulated coordinates and missing devices passed");
        } else if (mode === "bulletin") {
            await page.context().grantPermissions(["notifications", "background-sync"], {origin:base});
            const cdp = await page.context().newCDPSession(page);
            const ready = new Promise(resolve => cdp.on("ServiceWorker.workerRegistrationUpdated", e => {
                for (const r of e.registrations) if (r.scopeURL === base) resolve(r.registrationId);
            }));
            await cdp.send("ServiceWorker.enable");
            await page.goto(base);
            await page.evaluate(() => navigator.serviceWorker.ready.then(() => true));
            const registrationId = await ready;
            const click = name => page.getByRole("button", {name, exact:true}).click();
            const wait = text => page.getByText(text, {exact:true}).waitFor({timeout:5000});
            const cached = name => page.waitForFunction(async path =>
                !!(await caches.match(new URL(path, location.href))), name, {timeout:10000});
            await click("Schedule refresh");
            await wait("Scheduled");
            await cached("background-1");
            await click("Show cached notice");
            await wait("Local notice");
            await click("Clear cache");
            await wait("Cleared");
            await click("Show cached notice");
            await wait("Unavailable");
            await cdp.send("ServiceWorker.deliverPushMessage", {
                origin:new URL(base).origin, registrationId, data:"Local delivery"
            });
            await cached("push-latest");
            await click("Latest push");
            await wait("Local delivery");
            await click("Request persistence");
            await page.getByText(/^(granted|denied)$/).waitFor({timeout:5000});
            console.log("Background Sync, local CDP push event and persistence response passed");
        } else if (mode === "cabinet") {
            await page.goto(base);
            const click = name => page.getByRole("button", {name, exact:true}).click();
            const wait = text => page.getByText(text, {exact:true}).waitFor({timeout:5000});
            const note = "İstanbul · 42";
            await page.getByRole("textbox").fill(note);
            await click("Save");
            await wait("Notes saved");
            await click("Back up");
            await wait("Backup saved");
            await page.reload();
            await click("Open");
            await wait("Document opened");
            assert.equal(await page.getByRole("textbox").inputValue(), note);
            const download = page.waitForEvent("download", {timeout:5000});
            await click("Download notes");
            const file = await download;
            assert.equal(file.suggestedFilename(), "notes.txt");
            assert.equal(require("node:fs").readFileSync(await file.path(), "utf8"), note);
            await click("Delete notes");
            await wait("Notes deleted");
            await click("Open");
            await wait("Document unavailable");
            await page.getByRole("textbox").fill("");
            await click("Restore backup");
            await wait("Document opened");
            assert.equal(await page.getByRole("textbox").inputValue(), note);
            console.log("OPFS save, backup, reload, export, delete and restore passed");
        } else if (mode === "studio") {
            await page.goto(base);
            await page.getByRole("button", {name:"Send signal"}).click();
            for (const text of ["Signal ended", "Frame encoded", "Signal received"])
                await page.getByText(text, {exact:true}).waitFor({timeout:10000});
            assert.equal(await page.locator("section").evaluate(n => n.style.textAlign), "center");
            assert.equal(await page.locator("svg[aria-label='Signal level'] rect").count(), 1);
            assert.deepEqual(await page.evaluate(async () => {
                const {createBroker} = await import("./broker.mjs");
                const effects = [], results = [];
                for (const grants of [[], ["audio"]]) {
                    const b = createBroker(document.body, {grants}, e => effects.push(e));
                    const play = id => b.command({op:700,args:[id,530,500,10,0,0]});
                    results.push(play(1));
                    if (grants.length) {
                        results.push(play(1));
                        for (let i = 2; i <= 8; i++) play(i);
                        results.push(play(9));
                        results.push(b.command({op:701,args:[1,0,0,0,0,0]}));
                        results.push(play(1));
                    }
                    b.close();
                    results.push(play(2));
                }
                await new Promise(r => setTimeout(r, 600));
                return [results, effects.filter(e => e.kind === 2).length];
            }), [[-1,-1,0,-2,-4,0,0,-1],1]);
            console.log("Web Audio, WebCodecs, SVG, local WebRTC and cancellation passed");
        } else if (mode === "viewer") {
            await page.goto(base);
            const file = page.waitForEvent("filechooser", {timeout:5000});
            await page.getByRole("button", {name:"Select file"}).click();
            const buffer = Buffer.from("101,12\n102,30\n103,9\n".repeat(70000));
            await (await file).setFiles({name:"large.csv", mimeType:"text/csv", buffer});
            for (const text of ["Selected " + buffer.length + " bytes", "101,12", "102,30", "103,9"])
                await page.getByText(text, {exact:true}).waitFor({timeout:5000});
            console.log("large CSV preview passed");
        } else if (mode === "messages") {
            await page.goto(base);
            await page.getByText("Connected", {exact:true}).waitFor({timeout:5000});
            const text = "Merhaba dünya!";
            await page.getByRole("textbox").fill(text);
            await page.getByRole("button", {name:"Send"}).click();
            await page.getByText(text, {exact:true}).waitFor({timeout:5000});
            console.log("WebSocket round trip passed");
        } else if (mode === "dashboard-denied") {
            await page.goto(base + "blank.html");
            for (const worker of [false, true]) {
                await page.evaluate(async worker => {
                    const { start } = await import("./session.mjs");
                    const bytes = await (await fetch("./app.wasm")).arrayBuffer();
                    const descriptor = await (await fetch("./app.web.json")).json();
                    const policy = await (await fetch("./policy.json")).json();
                    policy.grants = policy.grants.filter(g => g !== "network");
                    window.dashboard = await start(bytes, descriptor, document.body, policy, {
                        worker, onError(error) { window.dashboardError = error.message; }
                    });
                }, worker);
                await page.waitForFunction(() => dashboard.stats().turns >= 2, null, {timeout:5000});
                await page.getByRole("button", {name:"Refresh stock"}).click();
                await page.getByText("Refresh failed", {exact:true}).waitFor({timeout:5000});
                await page.getByText("No saved count", {exact:true}).waitFor({timeout:5000});
                const state = await page.evaluate(() => {
                    const button = document.querySelector("button");
                    dashboard.close();
                    dashboard.close();
                    button.click();
                    return {...dashboard.stats(), error: window.dashboardError, buttons: document.querySelectorAll("button").length};
                });
                assert.equal(state.error, undefined);
                assert.equal(state.closed, true);
                assert.equal(state.handles, 0);
                assert.equal(state.buttons, 0);
                assert.equal(state.queued, 0);
                assert.equal(state.turns, 4);
                assert.deepEqual(requests, []);
                console.log(worker ? "worker" : "page", "dashboard denied", state);
            }
        } else if (mode === "dashboard") {
            await page.goto(base);
            await page.getByRole("button", {name:"Refresh stock"}).click();
            await page.getByText("Stock saved", {exact:true}).waitFor({timeout:10000});
            await page.getByText(expected, {exact:true}).waitFor({timeout:5000});
            await page.reload();
            await page.getByText(expected, {exact:true}).waitFor({timeout:5000});
            await page.getByRole("button", {name:"Refresh stock"}).click();
            await page.getByText("Refresh failed", {exact:true}).waitFor({timeout:10000});
            await page.getByText(expected, {exact:true}).waitFor();
            console.log("backend, dashboard, cache and unavailable backend passed");
        } else throw Error("unknown suite");
        assert.deepEqual(errors, []);
        console.log("Chromium", browser.version());
    } finally { await browser.close(); }
})().catch(error => { console.error(error); process.exitCode = 1; });
