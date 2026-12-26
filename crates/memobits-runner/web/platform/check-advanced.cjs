const {chromium}=require("playwright");
const http=require("node:http"), fs=require("node:fs"), path=require("node:path");
const assert=require("node:assert/strict");
const server=http.createServer((req,res)=>{
    const name=new URL(req.url,"http://localhost").pathname.slice(1);
    if(name==="test.html") return res.writeHead(200,{"content-type":"text/html"}).end("<!doctype html><main></main>");
    if(!/^[a-z-]+\.mjs$/.test(name)) return res.writeHead(404).end();
    try {res.writeHead(200,{"content-type":"text/javascript"}).end(fs.readFileSync(path.join(__dirname,name)));}
    catch {res.writeHead(404).end();}
});
(async()=>{
    await new Promise(r=>server.listen(0,"127.0.0.1",r));
    const browser=await chromium.launch();
    try {
        const page=await browser.newPage();
        await page.goto("http://127.0.0.1:"+server.address().port+"/test.html");
        await require("./advanced.cjs")({page,assert});
        await require("./location.cjs")({page,assert});
        await require("./devices.cjs")({page,assert});
        await require("./push.cjs")({page,assert});
        const authPage=await browser.newPage();
        await authPage.goto("http://localhost:"+server.address().port+"/test.html");
        try { await require("./webauthn.cjs")({page:authPage,assert}); }
        finally { await authPage.close(); }
        console.log("advanced Chromium checks passed");
    } finally {await browser.close(); server.close();}
})().catch(e=>{console.error(e); server.close(); process.exitCode=1;});
