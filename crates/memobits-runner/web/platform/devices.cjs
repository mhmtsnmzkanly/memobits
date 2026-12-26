// Exercise the broker with deterministic device adapters inside real Chromium.
// No chooser, physical peripheral or external endpoint is used here.
module.exports = async ({page, assert}) => {
    const results = await page.evaluate(async () => {
        const {createBroker} = await import("./broker.mjs");
        const enqueued = [], cleanup = [];
        const values = [0, 1, 128, 255];
        const fake = (key, value) =>
            Object.defineProperty(navigator, key, {configurable:true, value});
        fake("getGamepads", () => [{axes:[0.25], buttons:[{value:1}]}]);
        const readable = new ReadableStream({
            start(c) { c.enqueue(new Uint8Array(values)); },
            cancel() { cleanup.push("cancelled"); },
        });
        fake("serial", {requestPort:async () => ({
            readable, open:async () => {},
            close:async () => cleanup.push(readable.locked ? "locked" : "serial"),
        })});
        fake("usb", {requestDevice:async () => ({
            open:async () => {},
            selectConfiguration:async n => { if (n !== 1) throw Error(); },
            claimInterface:async n => { if (n !== 2) throw Error(); },
            transferIn:async (endpoint,count) => {
                if (endpoint !== 3 || count !== 4) throw Error();
                return {status:"ok", data:new DataView(Uint8Array.from(values).buffer)};
            },
            close:async () => cleanup.push("usb"),
        })});
        fake("bluetooth", {requestDevice:async () => ({gatt:{
            connect:async () => {},
            getPrimaryService:async () => ({
                getCharacteristic:async () => ({
                    readValue:async () => new DataView(Uint8Array.from(values).buffer),
                }),
            }),
            disconnect:() => cleanup.push("bluetooth"),
        }})});
        const devices = {
            1:{kind:"serial", filters:[{usbVendorId:1}], baudRate:9600},
            2:{kind:"usb", filters:[{vendorId:1}], interfaceNumber:2, endpointNumber:3},
            3:{kind:"bluetooth", service:"battery_service", characteristic:"battery_level"},
        };
        const broker = createBroker(document.createElement("div"), {
            grants:["advanced.devices","advanced.gamepad"], advanced:{devices}
        }, e => enqueued.push(e));
        const send = (op,id,a,b=0) => broker.command({op,args:[id,a,b,0,0,0]});
        const wait = async id => {
            for (let i=0; i<200; i++) {
                const e = enqueued.find(e=>e.id===id);
                if (e) {
                    if (e.status) throw Error("failed request "+id);
                    return e.text;
                }
                await new Promise(r=>setTimeout(r,5));
            }
            throw Error("timeout "+id);
        };
        try {
            send(621,1,0);
            const gamepad = JSON.parse(await wait(1));
            const reads = [];
            for (let n=1; n<=3; n++) {
                send(650,n+10,n,n);
                await wait(n+10);
                send(n===3 ? 652 : 653,n+20,n,4);
                reads.push(await wait(n+20));
            }
            const invalid = [send(650,40,4,4),send(653,41,1,513)];
            send(653,42,1,4);
            await new Promise(r=>setTimeout(r,5));
            broker.close();
            await new Promise(r=>setTimeout(r,25));
            return {gamepad,reads,invalid,cleanup:cleanup.sort(),late:enqueued.some(e=>e.id===42)};
        } finally {
            broker.close();
            for (const key of ["serial","usb","bluetooth","getGamepads"]) delete navigator[key];
        }
    });
    assert.deepEqual(results,{
        gamepad:{axes:[0.25],buttons:[1]},
        reads:Array(3).fill("000180ff"), invalid:[-1,-2],
        cleanup:["bluetooth","cancelled","serial","usb"],late:false
    });
};
