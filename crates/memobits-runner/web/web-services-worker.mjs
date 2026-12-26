import {createHost} from "./host.mjs";
import {eventState, guestCallbacks} from "./web-services-runtime.mjs";
let host, state, commands;
self.onmessage = async ({data}) => {
    try {
        if (data.type === "init") {
            state = eventState();
            host = await createHost(data.bytes, data.descriptor, {
                allow: ["custom"], custom: guestCallbacks(state, command => commands.push(command)),
            });
            self.postMessage({type: "ready"});
        } else if (data.type === "event" && host) {
            state = Object.assign(state, eventState(data.event));
            commands = [];
            const result = host.call("main");
            self.postMessage({type: "batch", commands, result});
        }
    } catch (error) {
        host?.close();
        self.postMessage({type: "error", error: String(error.message ?? error)});
    }
};
