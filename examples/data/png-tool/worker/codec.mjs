import {openListSession} from "./list-session.mjs";

// One trusted module and one job per dedicated Worker.
self.onmessage = async ({data}) => {
    self.onmessage = null;
    try {
        const {operation, input} = data;
        if (!(input instanceof Uint8Array) || input.length > 2097152 ||
            (operation !== "encode" && operation !== "decode")) throw Error("invalid request");
        const response = await fetch("./codec.wasm");
        if (!response.ok) throw Error("missing codec");
        const session = await openListSession(await response.arrayBuffer(), {maxBytes: 2097152});
        let output;
        try {
            session.restore(input);
            postMessage({started: true});
            output = session.query(operation);
            if (!output.length) throw Error("invalid image");
        } finally {
            session.close();
        }
        postMessage({output}, [output.buffer]);
    } catch (error) {
        postMessage({error: error.message});
    } finally {
        self.close();
    }
};
