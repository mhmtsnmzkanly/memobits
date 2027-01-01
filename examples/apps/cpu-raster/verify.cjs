const {chromium} = require("playwright");
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const http = require("node:http");
const {createHash} = require("node:crypto");
const {inflateSync} = require("node:zlib");
const root = path.join(__dirname, "target/site");
const server = http.createServer((req,res) => {
    const file = req.url.slice(1) || "index.html";
    if (!/^[a-z-]+\.(html|wasm|mjs)$/.test(file) || !fs.existsSync(path.join(root,file))) return res.writeHead(404).end();
    res.setHeader("Content-Type", {html:"text/html",mjs:"text/javascript",wasm:"application/wasm"}[file.split(".")[1]]);
    res.end(fs.readFileSync(path.join(root,file)));
});
const hash = bytes => createHash("sha256").update(bytes).digest("hex");
const golden = "4272046b6a0eda4318bedc96fbf485d68a03b9428f3465a5622ea4ca92007f4f";
async function run() {
    const {openListSession} = await import("./target/site/list-session.mjs");
    const session = await openListSession(fs.readFileSync(path.join(root,"render.wasm")));
    try {
        session.start("start");
        const pages = session.stats().pages, all = createHash("sha256"), times = [];
        for (let i=0;i<256;i++) {
            const t = performance.now();
            session.step("frame",i);
            times.push(performance.now()-t);
            all.update(session.snapshot(0,64000));
        }
        assert.equal(all.digest("hex"),"688eb7d2d0706f8597ac89343b4b6ea51836beaf3c07504e581b8e354bdf3bbb");
        assert.equal(session.stats().pages,pages);
        times.sort((a,b)=>a-b);
        console.log("Node median frame ms",(times[127]+times[128])/2,"pages",pages);
    } finally { session.close(); }
    await new Promise(resolve => server.listen(0, "127.0.0.1", resolve));
    const browser = await chromium.launch();
    try {
        const page = await browser.newPage({reducedMotion:"reduce",viewport:{width:1100,height:850}});
        const errors = [];
        page.on("pageerror",e=>errors.push(e.message));
        await page.goto("http://127.0.0.1:"+server.address().port);
        await page.waitForFunction(()=>document.querySelector("output").value==="TURN 038");
        const pixels = () => page.evaluate(async () => {
            const data = document.querySelector("canvas").getContext("2d").getImageData(0,0,320,200).data;
            return Array.from(new Uint8Array(await crypto.subtle.digest("SHA-256",data)), b=>b.toString(16).padStart(2,"0")).join("");
        });
        assert.equal(await pixels(),golden);
        if(process.argv[2]) await page.screenshot({path:process.argv[2]});
        const download = page.waitForEvent("download");
        await page.click("#save");
        const png = fs.readFileSync(await (await download).path());
        assert.equal(png.readUInt32BE(16),320);
        assert.equal(png.readUInt32BE(20),200);
        const rows = inflateSync(png.subarray(41,-16));
        const rgb = [];
        assert.equal(rows.length,1281*200);
        for(let i=0;i<rows.length;i+=1281) {
            assert.equal(rows[i],0);
            rgb.push(rows.subarray(i+1,i+1281));
        }
        assert.equal(hash(Buffer.concat(rgb)),golden);
        await page.click("#play");
        await page.waitForFunction(()=>document.querySelector("output").value!=="TURN 038");
        await page.click("#play");
        assert.notEqual(await pixels(),golden);
        await page.locator("input").fill("38");
        assert.equal(await pixels(),golden);
        assert.deepEqual(errors,[]);
        console.log(browser.version(),golden,png.length,await page.locator("#status").textContent());
    } finally {await browser.close();}
}
run().catch(e=>{console.error(e);process.exitCode=1;}).finally(()=>server.close());
