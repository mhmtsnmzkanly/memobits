module.exports = async ({ page, assert }) => {
    const result = await page.evaluate(async () => {
        const {createBroker} = await import("./broker.mjs");
        const events = [], root = document.createElement("div");
        const broker = createBroker(root, {
            grants:["advanced.files","advanced.network","advanced.html","advanced.css","advanced.svg","advanced.rtc","advanced.codecs","canvas"],
            limits:{handles:4},
            advanced:{namespace:"acceptance",files:{1:"sample"},
                routes:{1:{url:"./test.html",method:"GET",items:[42]}}}
        }, e => events.push(e));
        const cmd = (op,id,a=0,b=0,text="") => broker.command({op,args:[id,a,b,0,0,0],text});
        const wait = async id => {
            for (let i=0;i<1500;i++) {
                const event=events.find(e=>e.kind===2 && e.id===id);
                if(event) return event;
                await new Promise(r=>setTimeout(r,10));
            }
            throw Error("timeout "+id);
        };
        cmd(611,1,1,0,"persisted"); const write=await wait(1);
        cmd(610,2,1); const read=await wait(2);
        cmd(600,3,1,42); const fetch=await wait(3);
        cmd(612,4,1); const remove=await wait(4);
        const denied=cmd(620,5);
        cmd(643,20,0,0,"Section");
        cmd(645,20,0,1);
        cmd(640,21,0,100); // invalid height
        broker.command({op:640,args:[22,0,100,100,0,0]});
        broker.command({op:641,args:[0,22,1,2,30,40],text:"#abcdef"});
        broker.command({op:642,args:[22,0,0,0,0,0],text:"Diagram"});
        const html = root.querySelector("section")?.style.textAlign;
        const svg = root.querySelector("svg")?.getAttribute("aria-label");
        broker.command({op:200,args:[30,0,32,32,0,0]});
        cmd(670,8,30);
        const codec = await wait(8);
        cmd(674,7,0,0,"echo");
        const rtc = await wait(7);
        const invalid=cmd(610,6,99);
        broker.close();
        return {write:write.status,read:read.text,fetch:fetch.status,
            remove:remove.status,denied,invalid,html,svg,rtc:rtc.text,codec:codec.status === 0 && codec.bytes?.length > 0};
    });
    assert.deepEqual(result,{write:0,read:"persisted",fetch:0,remove:0,denied:-1,invalid:-1,html:"center",svg:"Diagram",rtc:"echo",codec:true});
};
