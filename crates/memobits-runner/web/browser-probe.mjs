import {createHost} from "./host.mjs";
import {contractTest} from "./contract-test.mjs";

// Used unchanged on the main thread and in a module worker.
export async function probe(bytes, descriptor, expected) {
    const contractChecks = await contractTest();
    const digest = new Uint8Array(await crypto.subtle.digest("SHA-256", bytes));
    const sha256 = Array.from(digest, n => n.toString(16).padStart(2, "0")).join("");
    let output = "";
    const start = performance.now();
    if (typeof expected === "string" && expected.startsWith("deny:")) {
        const service = expected.slice(5);
        if (!descriptor.required.includes(service)) throw Error("capability is not required");
        try {
            const unexpected = await createHost(bytes, descriptor, {allow: descriptor.required});
            unexpected.close();
        } catch (error) {
            if (error.message !== "missing " + service) throw error;
            return {sha256, value: expected, output, contractChecks};
        }
        throw Error("unsupported capability was granted");
    }
    const host = await createHost(bytes, descriptor, {
        allow: descriptor.required,
        write: text => { output += text; },
    });
    const initialMemoryBytes = host.memoryBytes();
    const value = host.call("main");
    if (value !== expected) throw Error(`expected ${expected}, got ${value}`);
    for (let i = 0; i < 100; i++) {
        if (host.call("main") !== expected) throw Error("unstable result");
    }
    const finalMemoryBytes = host.memoryBytes();
    host.close();
    let closed = false;
    try { host.call("main"); } catch { closed = true; }
    if (!closed) throw Error("closed host remained callable");
    let rejected = false;
    try {
        await createHost(bytes, {...descriptor, sha256: "invalid"});
    } catch { rejected = true; }
    if (!rejected) throw Error("digest mismatch accepted");
    return {sha256, value, output, initialMemoryBytes, finalMemoryBytes, contractChecks,
        elapsedMs: performance.now() - start};
}
