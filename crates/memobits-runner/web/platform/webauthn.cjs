module.exports = async ({page,assert}) => {
    const cdp = await page.context().newCDPSession(page);
    await cdp.send("WebAuthn.enable");
    const {authenticatorId} = await cdp.send("WebAuthn.addVirtualAuthenticator",{
        options:{protocol:"ctap2",transport:"internal",hasResidentKey:true,
            hasUserVerification:true,isUserVerified:true}
    });
    try {
        const result = await page.evaluate(async ()=>{
            const {createBroker} = await import("./broker.mjs");
            const events=[];
            const broker=createBroker(document.createElement("div"),{grants:["advanced.webauthn"]},
                e=>events.push(e),{
                    publicKey:async (id,signal,kind)=>{
                        if (id !== 1) throw 1;
                        const challenge=crypto.getRandomValues(new Uint8Array(32));
                        return kind === "create" ? {
                            challenge,rp:{id:location.hostname,name:"Local test"},
                            user:{id:new Uint8Array([1]),name:"test",displayName:"Test"},
                            pubKeyCredParams:[{type:"public-key",alg:-7}],
                            authenticatorSelection:{residentKey:"required",userVerification:"required"},
                            timeout:5000
                        } : {challenge,rpId:location.hostname,userVerification:"required",timeout:5000};
                    }
                });
            const wait=async id=>{
                for(let i=0;i<800;i++) {
                    const e=events.find(e=>e.kind===2 && e.id===id);
                    if(e) return e;
                    await new Promise(r=>setTimeout(r,10));
                }
                throw Error("WebAuthn timeout");
            };
            try {
                broker.command({op:661,args:[1,1,0,0,0,0]});
                const create=await wait(1);
                broker.command({op:660,args:[2,1,0,0,0,0]});
                const get=await wait(2);
                return {create:create.status,get:get.status,
                    attestation:!!JSON.parse(create.text || "{}").attestationObject,
                    signature:!!JSON.parse(get.text || "{}").signature};
            } finally {broker.close();}
        });
        assert.deepEqual(result,{create:0,get:0,attestation:true,signature:true});
    } finally {
        await cdp.send("WebAuthn.removeVirtualAuthenticator",{authenticatorId});
        await cdp.detach();
    }
};
