const {chromium} = require("playwright");
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const http = require("node:http");
const {createHash} = require("node:crypto");
const root = path.join(__dirname, "target/site");
const server = http.createServer((req,res) => {
    const file = req.url.slice(1) || "index.html";
    if (!/^[a-z-]+\.(html|wasm|mjs)$/.test(file) || !fs.existsSync(path.join(root,file))) return res.writeHead(404).end();
    res.setHeader("Content-Type", {html:"text/html",mjs:"text/javascript",wasm:"application/wasm"}[file.split(".")[1]]);
    res.end(fs.readFileSync(path.join(root,file)));
});
const hash = bytes => createHash("sha256").update(bytes).digest("hex");
async function run() {
    const {openListSession}=await import("./target/site/list-session.mjs");
    const hashes=[];
    for(const mode of [0,1]){
        const s=await openListSession(fs.readFileSync(path.join(root,"regatta.wasm")));
        try {
            s.start("start",mode);
            const n=mode?921600:307200;
            const ts=[];
            for(let i=-3;i<24;i++){
                const t=performance.now();
                s.step("frame",27,205);
                if(i>=0)ts.push(performance.now()-t);
            }
            ts.sort((a,b)=>a-b);
            hashes.push(hash(s.snapshot(0,n)));
            assert.equal(hashes[mode],[
                "ebd4ad3ee5a4f51a832858f7f688f9787d5eb0fdd1f5f71d7a85c55f9cc5d77e",
                "c8cf6e06472f17a61cf99a991d6a5c36aa3d1ffd9f0dc18eb3891e74f77d584b"
            ][mode]);
            const pages=s.stats().pages;
            for(let t=0;t<256;t+=16)s.step("frame",t,32);
            s.step("frame",283,205);
            assert.equal(hash(s.snapshot(0,n)),hashes[mode]);
            assert.equal(s.stats().pages,pages);
            console.log({n,medianMs:(ts[11]+ts[12])/2,pages,hash:hashes[mode]});
        } finally {s.close();}
    }
    await new Promise(resolve=>server.listen(0,"127.0.0.1",resolve));
    const browser=await chromium.launch();
    try{
        const page=await browser.newPage({viewport:{width:1200,height:940}});
        const errors=[];
        page.on("pageerror",e=>errors.push(e.message));
        await page.goto("http://127.0.0.1:"+server.address().port+"/regatta.html");
        const pixels=()=>page.evaluate(async()=>{
            const c=document.querySelector("canvas");
            const p=c.getContext("2d").getImageData(0,0,c.width,c.height).data;
            return [...new Uint8Array(await crypto.subtle.digest("SHA-256",p))].map(v=>v.toString(16).padStart(2,"0")).join("");
        });
        console.log(await page.locator("output").textContent());
        if(process.argv[2])await page.screenshot({path:process.argv[2],fullPage:true});
        assert.equal(await pixels(),hashes[1]);
        await page.selectOption("select","0");
        await page.waitForFunction(()=>document.querySelector("canvas").width===640);
        assert.equal(await pixels(),hashes[0]);
        await page.locator("#zoom").press("Home");
        assert.notEqual(await pixels(),hashes[0]);
        await page.mouse.move(220,260);
        await page.mouse.wheel(0,100);
        await page.waitForFunction(()=>document.querySelector("#zoom").value==="40");
        await page.mouse.down();
        await page.mouse.move(330,260);
        await page.mouse.up();
        const angle=await page.inputValue("#angle");
        assert.notEqual(angle,"27");
        await page.click("#spin");
        await page.waitForFunction(old=>document.querySelector("#angle").value!==old, angle);
        assert.deepEqual(errors,[]);
        console.log(browser.version(),"both resolutions match");
    } finally {await browser.close();}
}
run().catch(e=>{console.error(e);process.exitCode=1;}).finally(()=>server.close());
