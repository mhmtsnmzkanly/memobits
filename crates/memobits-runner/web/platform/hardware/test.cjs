// Run with xvfb-run -a node hardware/test.cjs HARDWARE_DIST and Playwright installed.
const { chromium } = require("playwright");
const http = require("node:http"),
    fs = require("node:fs"),
    path = require("node:path");
const assert = require("node:assert/strict");
if (!process.argv[2]) throw Error("usage: node hardware/test.cjs HARDWARE_DIST");
const root = fs.realpathSync(process.argv[2]);
const types = {
    ".html": "text/html",
    ".mjs": "text/javascript",
    ".js": "text/javascript",
    ".json": "application/json",
    ".wasm": "application/wasm",
    ".wav": "audio/wav",
};
const server = http.createServer((req, res) => {
    const name = new URL(req.url, "http://localhost").pathname.slice(1) || "index.html";
    if (!/^[A-Za-z0-9_.-]+$/.test(name)) return res.writeHead(404).end();
    try {
        const file = fs.realpathSync(path.join(root, name));
        if (path.dirname(file) !== root || !fs.statSync(file).isFile()) throw Error();
        res.writeHead(200, {
            "content-type": types[path.extname(file)] || "application/octet-stream",
        }).end(fs.readFileSync(file));
    } catch {
        res.writeHead(404).end();
    }
});
(async () => {
    await new Promise((resolve) => server.listen(0, "127.0.0.1", resolve));
    const base = "http://127.0.0.1:" + server.address().port;
    let context;
    try {
        context = await chromium.launchPersistentContext("", {
            headless: false,
            args: [
                "--no-sandbox",
                "--disable-dev-shm-usage",
                "--use-fake-device-for-media-stream",
                "--use-fake-ui-for-media-stream",
                "--enable-unsafe-webgpu",
                "--enable-unsafe-swiftshader",
                "--use-angle=swiftshader",
                "--autoplay-policy=no-user-gesture-required",
            ],
        });
        await context.grantPermissions(["notifications"], { origin: base });
        const page = await context.newPage(),
            errors = [];
        page.on("pageerror", (e) => errors.push(e.message));
        await page.goto(base + "/");
        const text = async (value) =>
            page.getByText(value, { exact: true }).waitFor({ timeout: 15000 });
        const click = async (name) => page.getByRole("button", { name, exact: true }).click();
        await click("Start camera");
        await text("Camera active. Inspect the preview.");
        await click("Stop camera");
        await text("Camera stopped");
        await click("Start camera");
        await text("Camera active. Inspect the preview.");
        await click("Stop camera");
        await click("Start microphone");
        await text("Microphone active. Speak to check the signal.");
        await page.waitForFunction(
            () =>
                [...document.querySelectorAll("p, span, div")].some(
                    (n) =>
                        n.childElementCount === 0 &&
                        /Microphone signal (detected|low)/.test(n.textContent),
                ),
            { timeout: 15000 },
        );
        await click("Stop microphone");
        await text("Microphone stopped");
        await click("Check WebGL");
        await text("Inspect the WebGL mesh.");
        await click("Check WebGPU");
        await text("Inspect the WebGPU triangle.");
        await click("Play test tone");
        await text("Playback started. Did you hear the tone?");
        assert.equal(await page.evaluate(() => Notification.permission), "granted");
        await click("Show test notification");
        await text("Notification requested. Check your system notifications.");
        assert.deepEqual(errors, []);
        console.log("hardware diagnostic checks passed", context.browser().version());
    } finally {
        await context?.close();
        server.closeAllConnections();
        server.close();
    }
})().catch((error) => {
    console.error(error);
    process.exitCode = 1;
    server.close();
});
