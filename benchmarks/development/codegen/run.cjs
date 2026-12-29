// Compare independently built artifacts. Run under the shared measurement queue.
const fs = require("node:fs"), os = require("node:os"), path = require("node:path");
const {spawnSync} = require("node:child_process");
const {createHash} = require("node:crypto");
const assert = require("node:assert/strict");
const {chromium} = require("playwright");
const hash = b => createHash("sha256").update(b).digest("hex");
const [before, after] = process.argv.slice(2).map(p => path.resolve(p));
assert(before && after, "supply baseline and candidate mb binaries");
const root = fs.mkdtempSync(path.join(os.tmpdir(), "mb-codegen-"));
function run(cmd, args, input = "") {
    const p = spawnSync(cmd, args, {encoding:"utf8", input, timeout:120000, maxBuffer: 16<<20});
    if (p.error || p.status !== 0) throw Error(JSON.stringify({cmd,args,status:p.status,stderr:p.stderr,error:p.error?.message}));
    return p.stdout;
}
function leb(n) {
    const out = [];
    do { const b = n & 127; n >>>= 7; out.push(n ? b|128 : b); } while(n);
    return Buffer.from(out);
}
function readLeb(b, pos) {
    let n=0, shift=0, x;
    do { x=b[pos.i++]; assert(x !== undefined && shift < 35); n += (x&127)*2**shift; shift+=7; } while(x&128);
    return n;
}
// Export the existing linear memory for observation. No instructions change.
function exposeMemory(b) {
    const pos={i:8}, out=[b.subarray(0,8)];
    let found=false;
    while(pos.i<b.length) {
        const id=b[pos.i++], size=readLeb(b,pos), data=b.subarray(pos.i,pos.i+size);
        pos.i+=size;
        let body=data;
        if(id===7) {
            const p={i:0}, count=readLeb(data,p);
            body=Buffer.concat([leb(count+1),data.subarray(p.i),Buffer.from([5]),Buffer.from("probe"),Buffer.from([2,0])]);
            found=true;
        }
        out.push(Buffer.from([id]),leb(body.length),body);
    }
    assert(found);
    return Buffer.concat(out);
}
// Runs in Node and Chromium. Each batch gets a fresh instance.
function guest(bytes) {
    const mod=new WebAssembly.Module(Uint8Array.from(bytes));
    const samples=[];
    const batch=1000;
    let initial, final, value;
    for(let i=0;i<15;i++) {
        const e=new WebAssembly.Instance(mod).exports;
        initial=e.probe.buffer.byteLength;
        const start=performance.now();
        let sum=0;
        for(let j=0;j<batch;j++) sum+=e.main();
        const ms=(performance.now()-start)/batch;
        value=sum/batch;
        final=e.probe.buffer.byteLength;
        if(i>=3) samples.push(ms);
        if(value!==42) throw Error("unexpected guest result "+value);
    }
    return {value,initial,final,batch,samples};
}
(async()=>{
    const browser=await chromium.launch();
    const page=await browser.newPage();
    try {
        console.log(JSON.stringify({node:process.version,chromium:browser.version(),compilers:[before,after].map(p=>({path:p,sha256:hash(fs.readFileSync(p))}))}));
        for(const name of ["stock-ledger","event-replay","mini-games"]) {
            const project="examples/apps/"+name+"/project.toml";
            const rows=[];
            let baseline;
            for(const [side,mb] of [before,after].entries()) {
                const input=name==="mini-games" ? "q\n" : "";
                const source=run(mb,["run","--project",project,"--allow","console"],input);
                if(side===0) baseline=source;
                else assert.equal(source,baseline,"compiler source result mismatch");
                for(const optimized of [false,true]) {
                    for(const format of ["core","component"]) {
                        const dest=path.join(root,"app.wasm");
                        const args=["build","--project",project,"--output",dest,...(format==="core"?["--core"]:[]),...(optimized?["--optimize"]:[])];
                        let expectedHash, bytes, samples=[];
                        for(let i=0;i<5;i++) {
                            for(const f of fs.readdirSync(root)) fs.unlinkSync(path.join(root,f));
                            const rss=path.join(root,"rss");
                            const start=performance.now();
                            run("/usr/bin/time",["-o",rss,"-f","%M",mb,...args]);
                            const ms=performance.now()-start;
                            bytes=fs.readFileSync(dest);
                            const sha=hash(bytes);
                            if(expectedHash) assert.equal(sha,expectedHash,"nondeterministic artifact");
                            expectedHash=sha;
                            if(i>=2) samples.push({ms,rssKiB:Number(fs.readFileSync(rss,"utf8"))});
                        }
                        const results={};
                        for(const engine of format==="core"?["wasmi","wasmtime"]:["wasmtime"]) {
                            results[engine]=run(mb,["run",dest,"--engine",engine,"--allow","console"],input);
                            assert.equal(results[engine],source,"source/ABI result mismatch");
                        }
                        let timing=null;
                        if(format==="core" && name!=="mini-games") {
                            const probe=[...exposeMemory(bytes)];
                            timing={node:guest(probe),chromium:await page.evaluate(guest,probe)};
                        }
                        rows.push({side,optimized,format,bytes:bytes.length,sha256:expectedHash,build:samples,
                            result:hash(Buffer.from(source)),timing});
                    }
                }
            }
            console.log(JSON.stringify({name,rows}));
        }
    } finally { await browser.close(); fs.rmSync(root,{recursive:true,force:true}); }
})().catch(e=>{console.error(e);process.exitCode=1;});
