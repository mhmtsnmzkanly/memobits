import {openListSession} from "./list-session.mjs";

const errors = ["OK", "Unknown error", "Syntax error", "Integer overflow",
    "Program limit exceeded", "Uninitialized variable", "Division by zero",
    "Instruction budget exhausted", "Declaration error", "Index out of range"];

export async function openCompiler(bytes) {
    const session = await openListSession(bytes, {maxBytes: 512 * 1024});
    return {
        close: () => session.close(),
        async run(source) {
            if (source.byteLength > 4096) return {status:4, offset:4096, error:errors[4]};
            session.restore(source);
            const [status,offset,bits] = session.query("evaluate");
            if (status) return {status, offset, error:errors[status] || "Rejected"};
            const wasm = session.query("compile");
            const mod = await WebAssembly.compile(wasm);
            if (WebAssembly.Module.imports(mod).length) throw Error("Unexpected imports");
            const instance = await WebAssembly.instantiate(mod, {});
            const value = bits | 0;
            if (instance.exports.main() !== value || instance.exports.main() !== value) {
                throw Error("Generated program disagrees with VM");
            }
            return {status:0, value, wasm, pages:session.stats().pages};
        }
    };
}
