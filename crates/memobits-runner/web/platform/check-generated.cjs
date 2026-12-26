const {chromium}=require("playwright");
const http=require("node:http"), fs=require("node:fs"), path=require("node:path");
const assert=require("node:assert/strict");
const root=fs.realpathSync(process.argv[2]);
const types={".mjs":"text/javascript",".wasm":"application/wasm",".json":"application/json",".html":"text/html"};
const server=http.createServer((req,res)=>{
    let name=new URL(req.url,"http://localhost").pathname.slice(1) || "index.html";
    if (!/^[a-zA-Z0-9_.-]+$/.test(name)) return res.writeHead(404).end();
    try {
        const file=path.join(root,name);
        res.writeHead(200,{"content-type":types[path.extname(file)] || "application/octet-stream"}).end(fs.readFileSync(file));
    } catch {res.writeHead(404).end();}
});
(async()=>{
    await new Promise(r=>server.listen(0,"127.0.0.1",r));
    const browser=await chromium.launch();
    try {
        const page=await browser.newPage();
        const errors=[];
        page.on("pageerror",e=>errors.push(e.message));
        await page.goto("http://127.0.0.1:"+server.address().port);
        await page.getByRole("button",{name:"Save"}).click();
        await page.getByText("Hello from Memobits").waitFor();
        await page.getByRole("button",{name:"Count"}).click();
        await page.getByText("5",{exact:true}).waitFor();
        assert.deepEqual(errors,[]);
        console.log("generated file and parallel job guest passed");
    } finally {await browser.close(); server.close();}
})().catch(e=>{console.error(e); server.close(); process.exitCode=1;});
