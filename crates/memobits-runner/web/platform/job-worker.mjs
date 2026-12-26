import {createTransport} from "./transport.mjs";
self.onmessage = async ({data}) => {
    self.onmessage = null;
    let transport;
    try {
        transport = await createTransport(data.bytes,data.descriptor);
        const turn = transport.step({kind:2,id:0,status:0,text:data.text});
        if (turn.commands.length) throw Error("job commands forbidden");
        self.postMessage({result:turn.result});
    } catch { self.postMessage({error:true}); }
    finally { transport?.close(); }
};
