// Run under a desktop display or xvfb-run -a node notifications.cjs PLATFORM_DIST.
const { chromium } = require("playwright"),
    http = require("node:http");
const fs = require("node:fs"),
    path = require("node:path"),
    assert = require("node:assert/strict");
(async () => {
    const root = fs.realpathSync(process.argv[2] || __dirname);
    const server = http.createServer((req, res) => {
        const name = new URL(req.url, "http://localhost").pathname.slice(1);
        if (!name) return res.writeHead(200, { "content-type": "text/html" }).end("<main></main>");
        if (!/^[a-z-]+\.mjs$/.test(name)) return res.writeHead(404).end();
        try {
            res.writeHead(200, { "content-type": "text/javascript" }).end(
                fs.readFileSync(path.join(root, name)),
            );
        } catch {
            res.writeHead(404).end();
        }
    });
    await new Promise((r) => server.listen(0, "127.0.0.1", r));
    const base = "http://127.0.0.1:" + server.address().port;
    let context;
    try {
        context = await chromium.launchPersistentContext("", {
            headless: false,
            args: ["--no-sandbox", "--disable-dev-shm-usage"],
        });
        await context.grantPermissions(["notifications"], { origin: base });
        const page = await context.newPage();
        await page.goto(base);
        await page.evaluate(async () => {
            const { createBroker } = await import("./broker.mjs");
            const events = [],
                broker = createBroker(
                    document.querySelector("main"),
                    { grants: ["notifications"], allowNotificationPrompt: true },
                    (e) => events.push(e),
                );
            const cmd = (op) =>
                broker.command({ op, args: [1, 0, 0, 0, 0, 0], text: "Local acceptance" });
            const button = document.createElement("button");
            button.textContent = "Request permission";
            button.onclick = () => {
                window.requestResult = cmd(305);
            };
            document.body.append(button);
            window.test = { broker, events, cmd };
        });
        await page.getByRole("button", { name: "Request permission" }).click();
        const result = await page.evaluate(async () => {
            for (let i = 0; i < 100 && !test.events.length; i++)
                await new Promise((r) => setTimeout(r, 10));
            const show = test.cmd(306);
            await new Promise((r) => setTimeout(r, 100));
            const close = test.cmd(307);
            test.broker.close();
            return {
                permission: Notification.permission,
                request: window.requestResult,
                show,
                close,
                events: test.events,
            };
        });
        assert.equal(result.permission, "granted");
        assert.equal(result.request, 0);
        assert.equal(result.show, 0);
        assert.equal(result.close, 0);
        assert.equal(result.events[0].kind, 53);
        assert.equal(result.events[0].status, 0);
        console.log("Native Chromium notification permission, creation and cleanup passed");
    } finally {
        await context?.close();
        server.closeAllConnections();
        server.close();
    }
})().catch((e) => {
    console.error(e);
    process.exitCode = 1;
});
