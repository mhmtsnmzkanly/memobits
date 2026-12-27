module.exports = async ({ page, base, assert }) => {
    await page.goto(base);
    for (const worker of [true, false]) {
        await page.evaluate(async (worker) => {
            const { start } = await import("/session.mjs");
            const [bytes, descriptor, policy] = await Promise.all([
                fetch("/probe.wasm").then((r) => r.arrayBuffer()),
                fetch("/probe.web.json").then((r) => r.json()),
                fetch("/probe-policy.json").then((r) => r.json()),
            ]);
            const root = document.createElement("section");
            root.id = "probe-root";
            document.body.append(root);
            window.probeErrors = [];
            window.probeSession = await start(bytes, descriptor, root, policy, {
                worker,
                onError: (e) => window.probeErrors.push(String(e)),
            });
        }, worker);
        await page.waitForFunction(() =>
            document.querySelector("#probe-root")?.textContent.includes("PASS: 5001 bytes"),
        );
        assert.equal(await page.locator("#probe-root input").inputValue(), "Merhaba 🌍");
        assert.equal(await page.locator("#probe-root canvas").count(), 2);
        const stamps = await page.locator("#probe-root canvas").first().evaluate((el) => {
            const g = el.getContext("2d");
            return [20, 36].map((y) => [...g.getImageData(68, y, 1, 1).data]);
        });
        assert.deepEqual(stamps, [[67, 160, 71, 255], [67, 160, 71, 255]]);
        assert.ok((await page.locator("#probe-root").textContent()).includes("Timer complete"));
        for (const value of ["Café 🌍", "İstanbul 🧪", "Final café 😀", "Café 🌍"]) {
            await page.locator("#probe-root input").fill(value);
            await page.waitForFunction(
                (value) => document.querySelector("#probe-root")?.textContent.includes(value),
                value,
            );
        }
        await page.locator("#probe-root button").click();
        await page.waitForFunction(() =>
            document.querySelector("#probe-root")?.textContent.includes("Submitted"),
        );
        assert.deepEqual(await page.evaluate(() => window.probeErrors), []);
        const stats = await page.evaluate(() => {
            const s = window.probeSession;
            s.close();
            const stats = s.stats();
            document.querySelector("#probe-root").remove();
            delete window.probeSession;
            return stats;
        });
        assert.equal(stats.closed, true);
        assert.equal(stats.handles, 0);
    }
};
