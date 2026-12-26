import {probe} from "./browser-probe.mjs";
self.onmessage = async ({data: {bytes, descriptor, expected}}) => {
    try {
        self.postMessage({result: await probe(bytes, descriptor, expected)});
    } catch (error) {
        self.postMessage({error: String(error.stack ?? error)});
    }
};
