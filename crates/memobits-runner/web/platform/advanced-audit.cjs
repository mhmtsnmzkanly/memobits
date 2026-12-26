// Local Chromium integration audit. Device acquisition is simulated; RTC, jobs,
// HTTP, cookies, canvas streams, and screen lifecycle run in the real browser.
const {chromium} = require("playwright");
const assert = require("node:assert/strict");
const http = require("node:http");
const fs = require("node:fs");
const path = require("node:path");
const crypto = require("node:crypto");
function fixture(spin) {
    const section = (id, bytes) => [id,bytes.length,...bytes];
    const body = spin ? [0,3,64,12,0,11,65,0,11] : [0,65,42,11];
    const bytes = Buffer.from([0,97,115,109,1,0,0,0,
        ...section(1,[1,96,0,1,127]),...section(3,[1,0]),
        ...section(7,[1,4,109,97,105,110,0,0]),...section(10,[1,body.length,...body])]);
    return {bytes:[...bytes],descriptor:{required:["custom"],optional:[],sha256:crypto.createHash("sha256").update(bytes).digest("hex")}};
}
let origin;
function serve(req,res) {
    const url = new URL(req.url,"http://localhost");
    if(url.pathname==="/audit") return res.writeHead(200,{"Content-Type":"text/html","Set-Cookie":"advanced_audit=local; SameSite=Lax; Path=/"}).end("<!doctype html><button id='capture'>Capture</button>");
    if(url.pathname==="/echo") {
        res.setHeader("Access-Control-Allow-Origin",origin);
        res.setHeader("Vary","Origin");
        res.setHeader("Access-Control-Allow-Headers","Authorization,Content-Type");
        if(req.method==="OPTIONS") return res.writeHead(204).end();
        return res.writeHead(200,{"Content-Type":"application/json"}).end(JSON.stringify({authorization:req.headers.authorization??null,cookie:req.headers.cookie??null,item:url.searchParams.get("item")}));
    }
    const name=url.pathname.slice(1);
    if(!/^[a-z-]+\.mjs$/.test(name)) return res.writeHead(404).end();
    try {const file=path.join(["host.mjs","isolated-limits.mjs"].includes(name)?path.dirname(__dirname):__dirname,name);const bytes=fs.readFileSync(file);res.writeHead(200,{"Content-Type":"text/javascript"}).end(bytes);}
    catch {res.writeHead(404).end();}
}
(async()=>{
    const servers=[http.createServer(serve),http.createServer(serve)];
    for(const server of servers) await new Promise(resolve=>server.listen(0,"127.0.0.1",resolve));
    origin="http://127.0.0.1:"+servers[0].address().port;
    const remote="http://127.0.0.1:"+servers[1].address().port;
    const browser=await chromium.launch({args:["--use-fake-ui-for-media-stream","--use-fake-device-for-media-stream","--auto-select-desktop-capture-source=Entire screen"]});
    try {
        const page=await browser.newPage();
        const errors=[];page.on("pageerror",error=>errors.push(error.message));
        await page.goto(origin+"/audit");
        const network=await page.evaluate(async ({origin,remote})=>{
            const {createBroker}=await import("./broker.mjs");const events=[];
            const broker=createBroker(document.createElement("div"),{grants:["advanced.network"],advanced:{origins:[origin,remote],routes:{
                1:{url:origin+"/echo",method:"GET",items:[7],cookies:true,auth:true},
                2:{url:remote+"/echo",method:"GET",items:[7],cookies:true},
                3:{url:"http://127.0.0.1:1/echo",method:"GET",items:[7]}
            }}},event=>events.push(event),{credentials:async id=>{if(id!==1)throw 1;return "Bearer audit-local";}});
            const command=(id,route,item)=>broker.command({op:600,args:[id,route,item,0,0,0]});
            const wait=async id=>{const deadline=Date.now()+5000;while(Date.now()<deadline){const e=events.find(e=>e.kind===2&&e.id===id);if(e)return e;await new Promise(r=>setTimeout(r,5));}throw Error("network completion timeout");};
            command(1,1,7);const local=await wait(1);command(2,2,7);const cross=await wait(2);
            const deniedOrigin=command(3,3,7),deniedItem=command(4,1,8);broker.close();
            return {local:JSON.parse(local.text),cross:JSON.parse(cross.text),deniedOrigin,deniedItem};
        },{origin,remote});
        assert.equal(network.local.authorization,"Bearer audit-local");assert.match(network.local.cookie,/advanced_audit=local/);assert.equal(network.local.item,"7");
        assert.equal(network.cross.authorization,null);assert.equal(network.cross.cookie,null);assert.equal(network.deniedOrigin,-1);assert.equal(network.deniedItem,-1);
        console.log("scoped auth/cookies and origin/item denial passed");

        const rtc=await page.evaluate(async()=>{
            const {createBroker}=await import("./broker.mjs");let peer;const events=[];
            const broker=createBroker(document.createElement("div"),{grants:["advanced.rtc"],advanced:{rtc:{1:{iceServers:[]}}}},e=>events.push(e),{
                signal:async(id,offer,signal)=>{
                    if(id!==1)throw 1;peer=new RTCPeerConnection({iceServers:[]});signal.addEventListener("abort",()=>peer.close(),{once:true});
                    peer.ondatachannel=({channel})=>channel.onmessage=e=>channel.send("reply:"+e.data);
                    await peer.setRemoteDescription(offer);await peer.setLocalDescription(await peer.createAnswer());
                    if(peer.iceGatheringState!=="complete")await new Promise(resolve=>peer.addEventListener("icegatheringstatechange",()=>{if(peer.iceGatheringState==="complete")resolve();}));
                    return peer.localDescription.toJSON();
                }
            });
            broker.command({op:675,args:[1,1,0,0,0,0],text:"hello"});
            const deadline=Date.now()+12000;while(!events.some(e=>e.kind===2&&e.id===1)&&Date.now()<deadline)await new Promise(r=>setTimeout(r,10));
            const result=events.find(e=>e.kind===2&&e.id===1);broker.close();peer?.close();return result;
        });
        assert.equal(rtc?.status,0);assert.equal(rtc.text,"reply:hello");console.log("local routed RTC exchange passed");

        const device=await page.evaluate(async()=>{
            const {createBroker}=await import("./broker.mjs");let resolve,requested=false,opened=0,closed=0;
            Object.defineProperty(navigator,"serial",{configurable:true,value:{requestPort:()=>{requested=true;return new Promise(r=>resolve=r);}}});
            const events=[];const broker=createBroker(document.createElement("div"),{grants:["advanced.devices"],advanced:{devices:{1:{kind:"serial",filters:[{usbVendorId:1}],baudRate:9600}}}},e=>events.push(e));
            broker.command({op:650,args:[1,1,10,0,0,0]});
            for(let i=0;i<100&&!requested;i++)await new Promise(r=>setTimeout(r,1));if(!requested)throw Error("device acquisition did not start");
            broker.close();resolve({open:async()=>opened++,close:async()=>closed++});
            for(let i=0;i<100&&closed===0;i++)await new Promise(r=>setTimeout(r,1));delete navigator.serial;
            return {opened,closed,events:events.length};
        });
        assert.equal(device.closed,1);assert.equal(device.events,0);console.log("delayed simulated serial acquisition disposed after shutdown");

        const afterClose=await page.evaluate(async()=>{
            const {createBroker}=await import("./broker.mjs");let prompts=0;
            Object.defineProperty(navigator,"serial",{configurable:true,value:{requestPort:async()=>{prompts++;throw Error("must not prompt");}}});
            const broker=createBroker(document.createElement("div"),{grants:["advanced.devices"],advanced:{devices:{1:{kind:"serial",filters:[{usbVendorId:1}],baudRate:9600}}}});
            broker.command({op:650,args:[1,1,1,0,0,0]});broker.close();await new Promise(r=>setTimeout(r,20));delete navigator.serial;return prompts;
        });
        assert.equal(afterClose,0);console.log("immediate shutdown prevents deferred permission prompt");

        await page.evaluate(async()=>{
            const {createBroker}=await import("./broker.mjs");const root=document.createElement("div");document.body.append(root);const events=[];
            const original=navigator.mediaDevices.getDisplayMedia.bind(navigator.mediaDevices);let captured;
            navigator.mediaDevices.getDisplayMedia=async options=>{captured=await original(options);return captured;};
            const broker=createBroker(root,{grants:["canvas","advanced.screen"]},e=>events.push(e));broker.command({op:200,args:[1,0,32,32,0,0]});
            document.getElementById("capture").onclick=()=>broker.command({op:671,args:[2,5,0,0,0,0]});
            window.auditScreen={broker,events,root,get stream(){return captured;},restore:()=>{navigator.mediaDevices.getDisplayMedia=original;root.remove();}};
        });
        await page.click("#capture");
        await page.waitForFunction(()=>window.auditScreen.events.some(e=>e.kind===2&&e.id===2),null,{timeout:12000});
        const screen=await page.evaluate(()=>{
            const state=window.auditScreen;const opened=state.events.find(e=>e.kind===2&&e.id===2);
            const painted=opened.status===0?state.broker.command({op:672,args:[5,1,0,0,0,0]}):null;
            const pixels=Array.from(state.root.querySelector("canvas").getContext("2d").getImageData(0,0,32,32).data);
            const paintedPixels=pixels.some((v,i)=>i%4===3 && v>0);
            state.broker.close();const stopped=state.stream?.getTracks().every(track=>track.readyState==="ended");state.restore();delete window.auditScreen;
            return {status:opened.status,painted,paintedPixels,stopped};
        });
        assert.equal(screen.status,0);assert.notEqual(screen.painted,-1);assert.equal(screen.paintedPixels,true);assert.equal(screen.stopped,true);console.log("Chromium fake display capture draw and track shutdown passed");

        const jobs=await page.evaluate(async fixtures=>{
            const {createJobPool}=await import("./jobs.mjs");
            const entries={1:{bytes:Uint8Array.from(fixtures.ok.bytes),descriptor:fixtures.ok.descriptor},2:{bytes:Uint8Array.from(fixtures.spin.bytes),descriptor:fixtures.spin.descriptor}};
            const pool=createJobPool(entries,{parallel:1,queued:1,timeoutMs:1000});
            const value=await pool.runJob(1,"input");
            const first=pool.runJob(2,"").catch(e=>e),second=pool.runJob(1,"").catch(e=>e),overflow=await pool.runJob(1,"").catch(e=>e);
            pool.close();const cancelled=await Promise.all([first,second]);const after=await pool.runJob(1,"").catch(e=>e);
            return {value,overflow,cancelled,after};
        },{ok:fixture(false),spin:fixture(true)});
        assert.deepEqual(jobs,{value:"42",overflow:4,cancelled:[3,3],after:1});console.log("real Wasm job success, overflow and active/queued shutdown passed");
        assert.deepEqual(errors,[]);console.log("advanced audit Chromium checks passed");
    } finally {await browser.close();for(const server of servers)await new Promise(r=>server.close(r));}
})().catch(error=>{console.error(error);process.exitCode=1;});
