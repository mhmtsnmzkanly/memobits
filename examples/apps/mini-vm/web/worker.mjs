import {openCompiler} from "./runtime.mjs";
self.onmessage = async ({data}) => {
    let compiler;
    try {
        const response = await fetch("./compiler.wasm");
        if (!response.ok) throw Error("Compiler unavailable");
        compiler = await openCompiler(await response.arrayBuffer());
        const answer = await compiler.run(new TextEncoder().encode(data));
        postMessage(answer, answer.wasm ? [answer.wasm.buffer] : []);
    } catch (e) {
        postMessage({error:e.message, status:-1});
    } finally { compiler?.close(); self.close(); }
};
