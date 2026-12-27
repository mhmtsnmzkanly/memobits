// Build a disposable, deliberately nonterminating variant of the session.
const {chromium} = require("playwright");
const {execFileSync} = require("node:child_process");
const fs = require("node:fs");
const path = require("node:path");

async function check({good, stuck}) {
    const {openWorkerSession} = await import("/worker-session.mjs");
    const options = {dispose:"dispose", timeoutMs:1500};
    const expect = async (promise, name) => {
        try { await promise; } catch (e) { if (e.name === name) return; throw e; }
        throw Error("Missing rejection " + name);
    };
    const job = await openWorkerSession(new Uint8Array(good), options);
    await job.start("start");
    let delay = 1;
    for (let i=0; delay===1 && i<16; i++) delay = await job.update("advance",0,0);
    if (delay!==4 || await job.update("advance",1,38)!==42) throw Error("bad result");
    await job.close();
    await job.close();
    await expect(job.stats(), "Error");
    for (const mode of ["deadline","abort","terminate"]) {
        const ctrl = new AbortController();
        const app = await openWorkerSession(new Uint8Array(stuck), {...options,signal:ctrl.signal});
        await app.start("start");
        const turn = app.update("advance",0,0);
        await expect(app.stats(),"Error");
        if (mode==="abort") setTimeout(()=>ctrl.abort(),20);
        if (mode==="terminate") setTimeout(()=>app.terminate(),20);
        await expect(turn,mode==="deadline"?"TimeoutError":"AbortError");
        await expect(app.update("advance",0,0),"Error");
        await app.close();
    }
    await expect(openWorkerSession(new Uint8Array([1]), options),"Error");
}

(async () => {
    const temp = fs.mkdtempSync(path.join(require("node:os").tmpdir(),"mb-deadline-"));
    const browser = await chromium.launch();
    try {
        fs.cpSync(path.join(__dirname,"src"),path.join(temp,"src"),{recursive:true});
        fs.copyFileSync(path.join(__dirname,"project.toml"),path.join(temp,"project.toml"));
        const file = path.join(temp,"src/main.mb");
        const code = fs.readFileSync(file,"utf8").replace("    let input:", "    loop if ticket == 0 { }\n    let input:");
        fs.writeFileSync(file,code);
        execFileSync(process.argv[3] || "mb",["build","--lib","--core","--session","--project",path.join(temp,"project.toml"),"--output",path.join(temp,"stuck.wasm")]);
        const page = await browser.newPage();
        await page.route("**/*",route=>{
            const name = new URL(route.request().url()).pathname.slice(1);
            if (!name) return route.fulfill({contentType:"text/html",body:"<!doctype html>"});
            if (!["list-session.mjs","state-worker.mjs","worker-session.mjs"].includes(name)) return route.abort();
            return route.fulfill({contentType:"text/javascript",path:"crates/memobits-runner/web/"+name});
        });
        await page.goto("http://localhost/");
        await page.evaluate(check,{good:[...fs.readFileSync(process.argv[2])],stuck:[...fs.readFileSync(path.join(temp,"stuck.wasm"))]});
        console.log("Worker completion, deadline, abort, termination and invalid module passed");
    } finally { fs.rmSync(temp,{recursive:true,force:true}); await browser.close(); }
})().catch(e=>{console.error(e);process.exitCode=1;});
