module.exports = async ({ page, assert }) => {
    const result = await page.evaluate(async () => {
        const {createBroker} = await import("./broker.mjs");
        const events = [], root = document.createElement("div");
        const broker = createBroker(root, {
            grants:["advanced.files","advanced.network"],
            limits:{handles:2},
            advanced:{namespace:"acceptance",files:{1:"sample"},
                routes:{1:{url:"./test.html",method:"GET",items:[42]}}}
        }, e => events.push(e));
        const cmd = (op,id,a=0,b=0,text="") => broker.command({op,args:[id,a,b,0,0,0],text});
        const wait = async id => {
            for (let i=0;i<500;i++) {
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
        const invalid=cmd(610,6,99);
        broker.close();
        return {write:write.status,read:read.text,fetch:fetch.status,
            remove:remove.status,denied,invalid};
    });
    assert.deepEqual(result,{write:0,read:"persisted",fetch:0,remove:0,denied:-1,invalid:-1});
};
