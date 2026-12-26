import {probePng} from "./png-probe.mjs";
self.onmessage = async ({data}) => {
    try { self.postMessage({result: await probePng(data.bytes, data.descriptor)}); }
    catch (error) { self.postMessage({error: String(error.message ?? error)}); }
};
