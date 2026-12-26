module.exports = async ({page,assert}) => {
    const context=page.context();
    await context.grantPermissions(["geolocation"]);
    await context.setGeolocation({latitude:41.1,longitude:29.1,accuracy:10});
    const result=await page.evaluate(async()=>{
        const {createBroker}=await import("./broker.mjs");
        const events=[];
        const broker=createBroker(document.createElement("div"),
            {grants:["advanced.location","advanced.persistence"]},e=>events.push(e));
        const wait=async id=>{
            for(let i=0;i<500;i++){
                const e=events.find(e=>e.kind===2&&e.id===id);
                if(e) return e;
                await new Promise(r=>setTimeout(r,10));
            }
            throw Error("location timeout");
        };
        try {
            broker.command({op:620,args:[1,0,0,0,0,0]});
            const location=await wait(1);
            broker.command({op:630,args:[2,0,0,0,0,0]});
            const persistence=await wait(2);
            return {status:location.status,coords:JSON.parse(location.text),
                persistence:persistence.text};
        } finally {broker.close();}
    });
    assert.equal(result.status,0);
    assert.deepEqual(result.coords,{latitude:41.1,longitude:29.1,accuracy:10});
    assert.ok(["granted","denied"].includes(result.persistence));
};
