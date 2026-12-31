import {createHost} from "./host.mjs";

// These trusted example entries all return i32 ! Error. Inspect the success
// cell only after checking the producer's private v12 entry layout.
export async function probe({bytes, descriptor, value, expected, samples, warmup, historical}) {
    let output = "";
    try {
        const unexpected = await createHost(bytes, descriptor, {write() {}});
        unexpected.close();
        throw Error("console grant was optional");
    } catch (error) {
        if (error.message !== "missing console") throw error;
    }

    if (historical) {
        try {
            const unexpected = await createHost(bytes, descriptor, {allow: ["console"], write() {}});
            unexpected.close();
            throw Error("write_str is now supported, update the historical probe");
        } catch (error) {
            if (error.message !== "unsupported operation memobits:console.write_str") throw error;
            return {refusal: error.message};
        }
    }
    const start = performance.now();
    const host = await createHost(bytes, descriptor, {
        allow: ["console"], write: text => { output += text; },
    });
    const setupMs = performance.now() - start;
    const initialBytes = host.memoryBytes();
    const timesMs = [];
    try {
        const module = await WebAssembly.compile(bytes);
        const [entry] = WebAssembly.Module.customSections(module, "memobits.entry");
        const layout = new DataView(entry);
        if (layout.getUint32(0) !== 0x0c010404) throw Error("expected v12 result<i32> at +4");
        for (let i = -warmup; i < samples; i++) {
            output = "";
            const t = performance.now();
            const [ptr, size] = host.call("main");
            const ms = performance.now() - t;
            if (size !== layout.getUint32(5, true) || !ptr || ptr % 16) throw Error("invalid result cell");
            const cell = host.readBytes(ptr, size);
            const result = new DataView(cell.buffer, cell.byteOffset);
            if (result.getUint8(0) !== 0 || result.getInt32(4, true) !== value || output !== expected) {
                throw Error("wrong outcome or transcript");
            }
            if (i >= 0) timesMs.push(ms);
        }
        return {setupMs, timesMs, initialBytes, finalBytes: host.memoryBytes()};
    } finally {
        host.close();
        try {
            host.call("main");
            throw Error("called a closed host");
        } catch (error) {
            if (error.message !== "host is closed") throw error;
        }
    }
}

if (typeof document === "undefined") {
    self.onmessage = async ({data}) => {
        try {
            self.postMessage({result: await probe(data)});
        } catch (error) {
            self.postMessage({error: String(error.stack ?? error)});
        }
    };
}
