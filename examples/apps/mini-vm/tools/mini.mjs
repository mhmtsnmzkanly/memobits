// Node supplies file and terminal I/O. Both compiler passes run in Memobits.
import {readFile, writeFile} from "node:fs/promises";
import {createInterface} from "node:readline/promises";
import {openCompiler} from "../target/site/runtime.mjs";

const [file, output, extra] = process.argv.slice(2);
if (extra || file === "--help") {
    console.log("node tools/mini.mjs [source.mini [new.wasm]]");
    process.exit(extra ? 2 : 0);
}
const compiler = await openCompiler(await readFile(new URL("../target/site/compiler.wasm",import.meta.url)));
function report(result) {
    if (result.status) console.error(result.error + " at byte " + result.offset);
    else console.log(result.value);
}
try {
    if (file) {
        const data = await readFile(file);
        const result = await compiler.run(data);
        report(result);
        process.exitCode = result.status;
        if (!result.status && output) await writeFile(output, result.wasm, {flag:"wx"});
    } else {
        const rl = createInterface({input:process.stdin,output:process.stdout});
        let prefix = "";
        const prompt = () => { if (process.stdin.isTTY) process.stdout.write("mini> "); };
        prompt();
        try {
            for await (const line of rl) {
                const text = line.trim();
                if (text === ":quit") break;
                if (text === ":reset") prefix = "";
                else if (text === ":show") console.log(prefix);
                else if (text) {
                    const query = text.startsWith("R");
                    const program = prefix + line + (query ? "" : "\nR 0;");
                    const result = await compiler.run(new TextEncoder().encode(program));
                    if (!query && !result.status) prefix += line + "\n";
                    else report(result);
                }
                prompt();
            }
        } finally { rl.close(); }
    }
} finally { compiler.close(); }
