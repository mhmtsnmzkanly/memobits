// Local subscription adapter test. No real PushManager endpoint is contacted.
module.exports = async ({page, assert}) => {
    const result = await page.evaluate(async () => {
        const {createBroker} = await import("./broker.mjs");
        const events = [], calls = [];
        let current, fail = true, unsubscribed = 0;
        const registration = {
            scope: new URL("./", location.href).href,
            pushManager: {
                getSubscription: async () => current,
                subscribe: async options => {
                    if (!options.userVisibleOnly) throw Error("visible delivery required");
                    current = {
                        options,
                        toJSON: () => ({endpoint:"local-fixture"}),
                        unsubscribe: async () => { current = undefined; unsubscribed++; return true; },
                    };
                    return current;
                },
            },
        };
        const sw = navigator.serviceWorker;
        Object.defineProperty(sw, "getRegistration", {configurable:true, value:async () => registration});
        const policy = {grants:["advanced.push"], pwa:true, push:{id:1,key:"A".repeat(87)}};
        const broker = createBroker(document.createElement("div"), policy, e=>events.push(e), {
            push:async (id, body) => {
                if (id !== 1 || body.subscription.endpoint !== "local-fixture") throw Error();
                calls.push(body.action);
                if (fail) throw Error("local registration refused");
            },
        });
        const send = (op,id,route=1) => broker.command({op,args:[id,route,0,0,0,0]});
        async function status(id) {
            for (let n=0; n<200; n++) {
                const e = events.find(e=>e.id===id);
                if (e) return e.status;
                await new Promise(r=>setTimeout(r,5));
            }
            throw Error("push timeout");
        }
        try {
            const denied = send(693,1,2);
            send(693,2);
            const duplicate = send(693,3);
            const refused = await status(2);
            const rolledBack = !current;
            fail = false;
            send(693,4);
            const saved = await status(4);
            send(694,5);
            const removed = await status(5);
            registration.scope += "other/";
            send(693,6);
            const wrongScope = await status(6);
            return {denied, duplicate, refused, rolledBack, saved, removed, wrongScope, unsubscribed, calls};
        } finally {
            delete sw.getRegistration;
            broker.close();
        }
    });
    assert.deepEqual(result, {
        denied:-1, duplicate:-4, refused:3, rolledBack:true, saved:0, removed:0, wrongScope:1,
        unsubscribed:2, calls:["subscribe","subscribe","unsubscribe"],
    });
};
