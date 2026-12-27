// Compare two web/ trees with identical Wasm requests in Chromium.
const path = require("node:path");
const { chromium } = require("playwright");
const { fixture } = require("../../../crates/memobits-runner/web/platform/security.cjs");

function cases() {
    const zero = [65, 0], load = [...zero, 40, 2, 0];
    return [1, 2, 3].map(width => {
        const length = 262140;
        const mask = [[255,1],[255,255,3],[255,255,255,7]][width - 1];
        const { bytes, descriptor } = fixture([
            ...Array(7).fill(zero).flat(), 65, 1, 16, 0, // begin
            ...zero, ...zero, 54, 2, 0, // memory[0] = 0
            3, 64, // loop
            ...load, 16, 1, 65, ...mask, 113, 65, width, 16, 2, // push(word(i) & mask, width)
            ...zero, ...load, 65, width, 106, 54, 2, 0, // i += width
            ...load, 65, 252, 255, 15, 73, 13, 0, 11, // br_if i < len
            16, 3, 65, 42,
        ], [
            ["wire_begin", 8, false], ["wire_word", 1, true], ["wire_push", 2, false],
            ["wire_finish", 0, false],
        ], [1, 1, 1, 1]);
        return { width, length, bytes, descriptor };
    });
}

async function main() {
    const roots = process.argv.slice(2).map(dir => path.resolve(dir));
    if (roots.length !== 2) throw Error("expected old and new runner web directories");
    const browser = await chromium.launch();
    try {
        const page = await browser.newPage();
        await page.route("**/*", route => {
            const url = new URL(route.request().url());
            if (url.pathname === "/") return route.fulfill({ contentType: "text/html", body: "" });
            const match = /^\/([01])\/(transport|host|isolated-limits)\.mjs$/.exec(url.pathname);
            if (!match) return route.abort();
            const [, revision, file] = match;
            const dir = file === "transport" ? "platform" : ".";
            return route.fulfill({
                path: path.join(roots[revision], dir, file + ".mjs"),
                contentType: "text/javascript",
            });
        });
        await page.goto("http://127.0.0.1/");
        const samples = await page.evaluate(async requests => {
            const rows = [];
            for (const { width, length, bytes, descriptor } of requests) {
                const hosts = [];
                try {
                    for (const version of [0, 1]) {
                        const sdk = await import("/" + version + "/transport.mjs");
                        hosts.push(await sdk.createTransport(Uint8Array.from(bytes), descriptor));
                    }
                    const input = Uint8Array.from({ length }, (_, i) => (i * 17 + 41) & 255);
                    const event = { kind: 1, id: 0, status: 0, bytes: input };
                    const ms = [[], []];
                    for (let i = -5; i < 21; ++i) {
                        for (const v of i % 2 ? [0, 1] : [1, 0]) {
                            const start = performance.now();
                            const { result, commands } = hosts[v].step(event);
                            const elapsed = performance.now() - start;
                            const output = commands[0].bytes;
                            if (result !== 42 || commands.length !== 1 || output.length !== length ||
                                output.some((b, j) => b !== ((j * 17 + 41) & 255))) {
                                throw Error("invalid packed output");
                            }
                            if (i >= 0) ms[v].push(elapsed);
                        }
                    }
                    rows.push({ width, length, ms });
                } finally {
                    for (const host of hosts) host.close();
                }
            }
            return rows;
        }, cases());
        console.log(JSON.stringify({ chromium: browser.version(), samples }));
    } finally {
        await browser.close();
    }
}
main().catch(error => { console.error(error); process.exitCode = 1; });
