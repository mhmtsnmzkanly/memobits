// Real Chromium acceptance. Pass the compiled app.wasm and app.web.json.
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const {createServer} = require("node:http");
const {chromium} = require("playwright");
const [wasm, descriptor] = process.argv.slice(2);
if (!wasm || !descriptor) throw Error("usage: verify-web-services.cjs APP.wasm APP.web.json");
const files = new Map([
    ["/app.wasm", ["application/wasm", fs.readFileSync(wasm)]],
    ["/app.web.json", ["application/json", fs.readFileSync(descriptor)]],
    ...["app.html","app-data.txt","host.mjs","web-services.mjs","web-services-runtime.mjs",
        "web-services-worker.mjs"].map(name => ["/" + name,
        [name.endsWith(".mjs") ? "text/javascript" : name.endsWith(".html") ? "text/html" : "text/plain",
            fs.readFileSync(path.join(__dirname, name))]]),
]);
const server = createServer((req, res) => {
    if (req.url === "/large") return res.end("x".repeat(5000));
    if (req.url === "/bad") return res.end(Buffer.from([255]));
    if (req.url === "/failure") { res.writeHead(500); return res.end("error"); }
    if (req.url === "/redirect") { res.writeHead(302, {Location:"/app-data.txt"}); return res.end(); }
    if (req.url === "/slow") return setTimeout(() => res.end("late"), 500);
    const file = files.get(new URL(req.url, "http://localhost").pathname);
    if (!file) { res.writeHead(404); return res.end(); }
    res.writeHead(200, {"Content-Type": file[0]}); res.end(file[1]);
});
const cors = createServer((req, res) => {
    if (req.url === "/yes") res.setHeader("Access-Control-Allow-Origin", "*");
    res.end("cors response");
});
(async () => {
    await new Promise(resolve => server.listen(0, "127.0.0.1", resolve));
    await new Promise(resolve => cors.listen(0, "127.0.0.1", resolve));
    let browser;
    try {
        browser = await chromium.launch(process.env.CHROMIUM_PATH ? {executablePath: process.env.CHROMIUM_PATH} : {});
        const page = await browser.newPage();
        const base = "http://127.0.0.1:" + server.address().port;
        const corsOrigin = "http://127.0.0.1:" + cors.address().port;
        await page.route("**/*", route => [base, corsOrigin].includes(new URL(route.request().url()).origin) ?
            route.continue() : route.abort());
        for (const mode of ["?main", ""]) {
            await page.goto(base + "/app.html" + mode);
            await page.getByRole("button", {name:"Read and save"}).waitFor();
            const pixels = await page.evaluate(() => {
                const [canvas, glCanvas] = document.querySelectorAll("canvas");
                const ctx = canvas.getContext("2d");
                const gl = glCanvas.getContext("webgl");
                const pixel = (x,y) => {
                    const p = new Uint8Array(4); gl.readPixels(x, glCanvas.height-1-y, 1,1, gl.RGBA,gl.UNSIGNED_BYTE,p);
                    return [...p];
                };
                return {canvas:[...ctx.getImageData(5,5,1,1).data], inside:pixel(3,3), outside:pixel(29,29)};
            });
            assert.deepEqual(pixels.canvas, [255,0,0,255]);
            assert.deepEqual(pixels.inside, [255,0,0,255]);
            assert.deepEqual(pixels.outside, [0,255,0,255]);
            await page.getByRole("button", {name:"Read and save"}).click();
            await page.getByText("Saved local response").waitFor();
            assert.equal(await page.locator("#app > div").evaluate(e => getComputedStyle(e).color), "rgb(0, 136, 0)");
            assert.equal(await page.locator("#error").textContent(), "");
            console.log(mode || "worker", pixels, "fetch and IndexedDB round-trip passed");
        }
        const results = await page.evaluate(async () => {
            const {createBrowserServices} = await import("/web-services-runtime.mjs");
            const root = document.createElement("div"), events = [];
            const broker = createBrowserServices(root, {grants:["dom","storage","network"],
                endpoints:{1:"https://example.invalid/"}, storage:{namespace:"test",keys:[1]}}, e => events.push(e));
            const cmd = (op,args,text="") => broker.command({op,args,text});
            cmd("canvas",[1,0,10,10]); // denied capability
            cmd("button",[2,0]); cmd("set_text",[2],"<img src=x>");
            cmd("set_color",[2],"url(https://example.invalid)");
            cmd("fetch_start",[8,1]); cmd("store_get",[9,2]);
            cmd("label",[3,0]); cmd("button",[4,3]); cmd("set_text",[3],"erase");
            cmd("release",[3]); cmd("release",[2]);
            const before = broker.stats(); broker.close();
            return {events, before, after:broker.stats(), children:root.children.length};
        });
        assert.deepEqual(results.events.map(x=>x.status), [1,2,1,1,2]);
        assert.equal(results.before.handles, 0);
        assert.equal(results.after.closed, true); assert.equal(results.children, 0);
        console.log("deny, validation and cleanup passed");
        const extra = await page.evaluate(async corsOrigin => {
            const {createBrowserServices} = await import("/web-services-runtime.mjs");
            const root = document.createElement("div"), events = [];
            const broker = createBrowserServices(root, {
                grants:["dom","network","storage"], origins:[corsOrigin],
                endpoints:{1: corsOrigin+"/yes", 2: corsOrigin+"/no", 3:"/large", 4:"/bad",
                    5:"/failure", 6:"/redirect", 7:"/slow"},
                storage:{namespace:"acceptance", keys:[1]},
            }, e => events.push(e));
            const cmd = (op,args,text="") => broker.command({op,args,text});
            const wait = async id => {
                for (let i=0;i<300;i++) {
                    const found = events.find(e => e.id === id);
                    if (found) return found;
                    await new Promise(r=>setTimeout(r,10));
                }
                throw Error("timeout " + id);
            };
            cmd("button",[1,0]); cmd("set_text",[1],"<img src=x>");
            const safe = root.firstChild.textContent === "<img src=x>" && !root.querySelector("img");
            cmd("canvas",[2,0,10,10]); cmd("gl_canvas",[3,0,10,10]); cmd("rect",[99,0,0,1,1]);
            for (let i=1;i<=6;i++) cmd("fetch_start",[10+i,i]);
            const statuses = [];
            for (let i=1;i<=6;i++) statuses.push((await wait(10+i)).status);
            cmd("store_get",[20,1]); const missing = (await wait(20)).status;
            cmd("store_put",[21,1],"persisted"); await wait(21);
            broker.close();
            const second = createBrowserServices(root, {grants:["storage","network"],
                endpoints:{7:"/slow"}, storage:{namespace:"acceptance",keys:[1]}}, e=>events.push(e));
            second.command({op:"store_get",args:[22,1]});
            const persisted = (await wait(22)).text;
            second.command({op:"store_delete",args:[23,1]}); await wait(23);
            second.command({op:"store_get",args:[24,1]}); const deleted = (await wait(24)).status;
            second.command({op:"fetch_start",args:[25,7]}); second.close();
            await new Promise(r=>setTimeout(r,600));
            return {safe,statuses,missing,persisted,deleted,late:events.some(e=>e.id===25),
                denied:events.filter(e=>e.kind===3).map(e=>e.status),closed:second.stats().closed};
        }, corsOrigin);
        assert.equal(extra.safe,true);
        assert.deepEqual(extra.statuses,[0,3,3,3,3,3]);
        assert.equal(extra.missing,5); assert.equal(extra.persisted,"persisted"); assert.equal(extra.deleted,5);
        assert.equal(extra.late,false); assert.equal(extra.closed,true);
        assert.deepEqual(extra.denied,[1,1,1]);
        const closures = await page.evaluate(async () => {
            const {startWebApp} = await import("/web-services.mjs");
            const bytes = await (await fetch("/app.wasm")).arrayBuffer();
            const descriptor = await (await fetch("/app.web.json")).json();
            const out = [];
            for (const worker of [false,true]) {
                const root = document.createElement("div"); document.body.append(root);
                let calls = 0;
                const app = await startWebApp(bytes, descriptor, root, {
                    grants:["dom","canvas","webgl","network","storage"],
                    endpoints:{1:"/app-data.txt"},storage:{namespace:"close-test",keys:[1]},
                }, {worker,onResult:()=>calls++});
                for (let i=0; !root.querySelector("button") && i<200; i++)
                    await new Promise(r=>setTimeout(r,10));
                const button = root.querySelector("button");
                if (!button) throw Error("missing button");
                app.close(); const before = calls; button.click();
                await new Promise(r=>setTimeout(r,50));
                out.push({stats:app.stats(),children:root.children.length,unchanged:calls===before});
                root.remove();
            }
            return out;
        });
        for (const c of closures) {
            assert.deepEqual(c.stats,{handles:0,pending:0,closed:true});
            assert.equal(c.children,0); assert.equal(c.unchanged,true);
        }
        const limits = await page.evaluate(async () => {
            const {createBrowserServices, guestCallbacks, eventState} = await import("/web-services-runtime.mjs");
            const {startWebApp} = await import("/web-services.mjs");
            const bytes = await (await fetch("/app.wasm")).arrayBuffer();
            const descriptor = await (await fetch("/app.web.json")).json();
            const deniedModes = [];
            for (const worker of [false,true]) {
                const root = document.createElement("div");
                const results = [];
                const app = await startWebApp(bytes, descriptor, root, {}, {worker,onResult:r=>results.push(r)});
                for (let i=0; results.length<6 && i<200; i++) await new Promise(r=>setTimeout(r,10));
                deniedModes.push({children:root.children.length, failures:results.filter(r=>r===1).length});
                app.close();
            }
            const root = document.createElement("div"), events = [];
            const broker = createBrowserServices(root, {grants:["dom","canvas","webgl","storage","network"],
                endpoints:{1:"/slow",2:"/failure"}, storage:{namespace:"limits",keys:[1]}}, e=>events.push(e));
            const cmd = (op,args,text="") => broker.command({op,args,text});
            cmd("button",[1,0]); cmd("canvas",[2,0,10,10]); cmd("gl_canvas",[3,0,10,10]);
            cmd("rect",[3,0,0,1,1]); cmd("gl_clear",[2,0]);
            cmd("release",[2]); cmd("rect",[2,0,0,1,1]);
            cmd("set_text",[1],"x".repeat(4096));
            const exact = root.firstChild.textContent.length;
            cmd("set_text",[1],"x".repeat(4097));
            cmd("store_put",[90,1],"x".repeat(4097));
            cmd("store_put",[91,2],"x");
            const invalid = events.map(e=>e.status);
            for (let i=0;i<17;i++) cmd("fetch_start",[100+i,1]);
            const pendingLimit = events.find(e=>e.id===116)?.status;
            broker.close();
            const bad = createBrowserServices(root,{grants:["storage"],
                storage:{namespace:"../escape",keys:[1]}},e=>events.push(e));
            bad.command({op:"store_get",args:[200,1]}); bad.close();
            const namespace = events.find(e=>e.id===200)?.status;
            const rateEvents = [];
            const rate = createBrowserServices(root,{grants:["network"],endpoints:{1:"/failure"}},e=>rateEvents.push(e));
            for (let i=0;i<32;i++) {
                rate.command({op:"fetch_start",args:[300+i,1]});
                for (let j=0; !rateEvents.some(e=>e.id===300+i) && j<200; j++)
                    await new Promise(r=>setTimeout(r,10));
            }
            rate.command({op:"fetch_start",args:[400,1]});
            const quota = rateEvents.find(e=>e.id===400)?.status; rate.close();
            const state = eventState(), sent = [];
            const cb = guestCallbacks(state,x=>sent.push(x));
            cb.text_reset(); cb.text_byte(255); cb.set_text(1);
            cb.text_byte(65); cb.set_text(1);
            return {deniedModes,exact,invalid,pendingLimit,namespace,quota,sent};
        });
        for (const m of limits.deniedModes) { assert.equal(m.children,0); assert.ok(m.failures>=4); }
        assert.equal(limits.exact,4096);
        assert.deepEqual(limits.invalid,[2,2,2,2,2,1]);
        assert.equal(limits.pendingLimit,4); assert.equal(limits.namespace,1); assert.equal(limits.quota,4);
        assert.equal(limits.sent[0].op,"invalid"); assert.equal(limits.sent[1].text,"A");
        console.log("CORS, network errors, storage lifecycle, cancellation, close and limits passed");
    } finally { await browser?.close(); await new Promise(resolve => server.close(resolve));
        await new Promise(resolve => cors.close(resolve)); }
})().catch(error => { console.error(error); process.exitCode = 1; });
