const assert = require("node:assert/strict");
const http = require("node:http");
const {chromium} = require("playwright");
const [base, native, expected] = process.argv.slice(2);

(async () => {
    let mode = "ok", requests = 0, releaseResponse;
    const fixture = http.createServer(async (req, res) => {
        requests++;
        if (releaseResponse) await releaseResponse;
        assert.equal(req.url, "/stock/v1");
        assert.equal(req.headers.cookie, undefined);
        res.setHeader("Access-Control-Allow-Origin", mode === "cors" ? "http://127.0.0.1:1" : new URL(base).origin);
        if (mode === "redirect") return res.writeHead(302, {Location:"/unexpected"}).end();
        const data = {empty:[0,0,0,0], short:[12], malformed:[255,255,0,0], slow:[1,0,2,0]};
        const bytes = Buffer.from(data[mode] || [12,0,30,0]);
        setTimeout(() => res.end(bytes), mode === "slow" ? 1900 : 40);
    });
    await new Promise(resolve => fixture.listen(0, "127.0.0.1", resolve));
    const origin = "http://127.0.0.1:" + fixture.address().port;
    const browser = await chromium.launch();
    try {
        for (const worker of [false, true]) {
            const page = await browser.newPage({viewport:{width:320,height:640}});
            page.setDefaultTimeout(5000);
            const status = text => page.getByRole("status").filter({hasText:text}).waitFor();
            const button = page.getByRole("button", {name:"Refresh stock"});
            async function refresh(scenario, terminal) {
                mode = scenario;
                const before = requests;
                let release;
                releaseResponse = new Promise(resolve => { release = resolve; });
                try {
                    const sent = page.waitForRequest(origin + "/stock/v1");
                    await button.click();
                    await sent;
                    await status("Fetching stock");
                    assert.equal(await button.isDisabled(),true);
                } finally {
                    release();
                    releaseResponse = undefined;
                }
                await status(terminal);
                assert.equal(await button.isEnabled(),true);
                assert.equal(requests,before+1);
            }
            async function open(endpoint, deny = []) {
                await page.goto(base + "blank.html");
                const actual = await page.evaluate(async ({worker,endpoint,deny}) => {
                    const {start} = await import("./session.mjs");
                    const bytes = await (await fetch("./app.wasm")).arrayBuffer();
                    const descriptor = await (await fetch("./app.web.json")).json();
                    const policy = await (await fetch("./policy.json")).json();
                    policy.origins = [endpoint];
                    policy.endpoints[1] = endpoint + "/stock/v1";
                    policy.grants = policy.grants.filter(g => !deny.includes(g));
                    window.app = await start(bytes,descriptor,document.body,policy,{worker});
                    return Array.from(new Uint8Array(await crypto.subtle.digest("SHA-256",bytes)),
                        n => n.toString(16).padStart(2,"0")).join("");
                }, {worker,endpoint,deny});
                assert.equal(actual, expected);
            }
            async function close() {
                const stats = await page.evaluate(() => { app.close(); app.close(); return app.stats(); });
                assert.equal(stats.handles,0);
                assert.equal(stats.queued,0);
                assert.equal(stats.closed,true);
                assert.equal(await page.locator("canvas,button").count(),0);
            }
            await open(worker ? origin : native);
            await status("No saved stock");
            await button.press("Enter");
            await status("Stock saved");
            await page.getByText("Aisle A: 12 · Aisle B: 30 · Total: 42").waitFor();
            assert.equal(await page.evaluate(() => document.body.scrollWidth <= innerWidth),true);
            assert.equal(await page.locator("canvas").first().evaluate(el =>
                el.getContext("2d").getImageData(1,1,1,1).data[3]),255);
            await close();
            await open(origin);
            await status("Saved stock");
            const lost = await page.evaluate(() => {
                const canvas = document.querySelectorAll("canvas")[1];
                const extension = canvas?.getContext("webgl2")?.getExtension("WEBGL_lose_context");
                if (!extension) return false;
                window.oldSurface = canvas;
                extension.loseContext();
                return true;
            });
            if (lost) {
                await page.waitForFunction(() => !oldSurface.isConnected &&
                    document.querySelectorAll("canvas").length === 2);
            } else console.log("Skipped context loss: WebGL2 loss extension unavailable");
            // Inspect the draw before the browser discards its drawing buffer.
            const graphics = await page.evaluate(() => {
                const surface = document.querySelectorAll("canvas")[1];
                const gl = surface?.getContext("webgl2");
                if (!gl) return false;
                window.refreshedSurface = surface;
                const draw = gl.drawArrays.bind(gl);
                gl.drawArrays = (...args) => {
                    draw(...args);
                    const pixel = new Uint8Array(4);
                    gl.readPixels(100,12,1,1,gl.RGBA,gl.UNSIGNED_BYTE,pixel);
                    window.drawAlpha = pixel[3];
                };
                return true;
            });
            if (lost) assert.equal(graphics,true);
            const initial = requests;
            await button.evaluate(b => { b.click(); b.click(); });
            await status("Stock saved");
            assert.equal(requests,initial+1);
            if (graphics) assert.equal(await page.evaluate(() => window.drawAlpha),255);
            await refresh("empty","Stock saved");
            await page.getByText("Aisle A: 0 · Aisle B: 0 · Total: 0").waitFor();
            assert.equal(await page.locator("canvas").first().evaluate(el =>
                el.getContext("2d").getImageData(1,1,1,1).data[3]),0);
            if (graphics) assert.equal(await page.evaluate(() => !window.refreshedSurface.isConnected),true);
            await refresh("ok","Stock saved");
            for (const [scenario, message] of [["short","Invalid snapshot length"],
                ["malformed","Invalid stock count"], ["cors","Offline"], ["redirect","Offline"], ["slow","Offline"]]) {
                await refresh(scenario,message);
                await page.getByText(/Total: 42/).waitFor();
            }
            await refresh("ok","Stock saved");
            await page.waitForTimeout(500);
            await page.getByText(/Total: 42/).waitFor();
            mode = "slow";
            await button.click();
            await status("Fetching stock");
            await close();
            mode = "ok";
            await open(origin, ["canvas","webgl","network"]);
            await status("Saved stock");
            await button.click();
            await status("Refresh denied");
            await page.getByText(/Total: 42/).waitFor();
            await close();
            await open(origin,["storage"]);
            await status("Storage denied");
            await close();
            await page.goto(base);
            await status("Saved stock");
            await page.evaluate(() => navigator.serviceWorker.ready.then(() => true));
            await page.context().setOffline(true);
            await page.reload();
            await status("Saved stock");
            await page.getByText(/Total: 42/).waitFor();
            await page.close();
            console.log(worker ? "worker" : "page",expected,"inventory UI passed");
        }
    } finally {
        await browser.close();
        fixture.close();
    }
})().catch(error => {console.error(error);process.exitCode = 1;});
