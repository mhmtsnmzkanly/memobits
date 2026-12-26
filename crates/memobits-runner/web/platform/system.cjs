module.exports = async ({ page, base, assert }) => {
    await page.context().grantPermissions(["clipboard-read", "clipboard-write"], { origin: base });
    const result = await page.evaluate(async () => {
        const { createBroker } = await import("./broker.mjs");
        const root = document.createElement("div");
        document.body.append(root);
        const events = [];
        const p = {
            grants: ["timer", "clipboard", "notifications", "routing", "state", "components", "ui"],
            routing: { scope: "acceptance", routes: [0, 1, 2] },
        };
        const broker = createBroker(root, p, (e) => events.push(e));
        const cmd = (op, args = [], text = "") =>
            broker.command({ op, args: Array.from({ length: 6 }, (_, i) => args[i] ?? 0), text });
        const wait = async (kind, id) => {
            for (let i = 0; i < 200; i++) {
                const e = events.find((e) => e.kind === kind && e.id === id);
                if (e) return e;
                await new Promise((r) => setTimeout(r, 10));
            }
            throw Error("missing event " + kind + "/" + id);
        };
        cmd(3, [1], "initial");
        cmd(320, [7], "<img src=x>");
        cmd(322, [7, 1]);
        const safe = root.textContent === "<img src=x>" && !root.querySelector("img");
        cmd(320, [7], "updated");
        const reactive = root.textContent === "updated";
        cmd(321, [2, 7]);
        const state = (await wait(56, 2)).text;
        for (let i = 0; i < 300; i++) {
            cmd(3, [100], "temporary");
            if (cmd(322, [1000 + i, 100]) !== 0) throw Error("binding quota leak");
            cmd(24, [100]);
        }
        cmd(3, [100], "fresh");
        cmd(320, [1000], "stale");
        const noStaleUpdate = root.lastChild.textContent === "fresh";
        cmd(24, [100]);
        if (!noStaleUpdate) throw Error("stale binding updated reused handle");
        cmd(323, [7, 1]);
        cmd(320, [7], "detached");
        const unbound = root.textContent === "updated";
        cmd(330, [3, 0], "component");
        cmd(3, [11, 3], "child");
        const child = root.lastChild.lastChild;
        cmd(331, [3], "changed");
        const preserved = child?.isConnected && child.textContent === "child";
        const component = root.lastChild.firstChild.textContent;
        cmd(332, [3]);
        const released = !child?.isConnected;
        const notified = cmd(306, [12], "Test notification");
        cmd(300, [4, 10, 1]);
        await wait(50, 4);
        cmd(301, [4]);
        cmd(302, [5]);
        await wait(51, 5);
        cmd(304, [6], "clipboard test");
        const write = (await wait(52, 6)).status;
        cmd(303, [8]);
        const clip = await wait(52, 8);
        cmd(305, [9]);
        const permission = events.at(-1).status;
        cmd(310, [1]);
        await wait(55, 1);
        const hash = location.hash;
        cmd(310, [99]);
        const denied = events.at(-1).status;
        cmd(300, [10, 10, 1]);
        broker.close();
        const count = events.length;
        await new Promise((r) => setTimeout(r, 60));
        const cleaned = events.length === count && root.children.length === 0;
        const none = [];
        const blocked = createBroker(root, {}, (e) => none.push(e));
        for (const op of [300, 303, 305, 310, 320, 330])
            blocked.command({ op, args: [1, 0, 0, 0, 0, 0] });
        blocked.close();
        root.remove();
        return {
            safe,
            reactive,
            state,
            unbound,
            component,
            preserved,
            released,
            notified,
            write,
            clip: clip.text,
            clipStatus: clip.status,
            permission,
            hash,
            denied,
            cleaned,
            blocked: none.map((e) => e.status),
        };
    });
    await page.evaluate(async () => {
        const { createBroker } = await import("./broker.mjs");
        history.replaceState(null, "", "#mb-deep-2");
        const events = [],
            root = document.createElement("div");
        const broker = createBroker(
            root,
            { grants: ["routing"], routing: { scope: "deep", routes: [0, 1, 2] } },
            (e) => events.push(e),
        );
        const cmd = (op, a = 0) => broker.command({ op, args: [a, 0, 0, 0, 0, 0] });
        cmd(311);
        cmd(310, 1);
        window.__routeTest = { broker, events };
    });
    await page.goBack();
    const routes = await page.evaluate(async () => {
        const t = window.__routeTest;
        for (
            let i = 0;
            i < 100 && !t.events.some((e) => e.kind === 55 && e.id === 2 && e !== t.events[0]);
            i++
        )
            await new Promise((r) => setTimeout(r, 10));
        const ids = t.events.filter((e) => e.kind === 55).map((e) => e.id);
        t.broker.close();
        delete window.__routeTest;
        return ids;
    });
    assert.deepEqual(routes, [2, 1, 2]);
    assert.deepEqual(result, {
        safe: true,
        reactive: true,
        state: "updated",
        unbound: true,
        component: "changed",
        preserved: true,
        released: true,
        notified: -1,
        write: 0,
        clip: "clipboard test",
        clipStatus: 0,
        permission: 1,
        hash: "#mb-acceptance-1",
        denied: 1,
        cleaned: true,
        blocked: [1, 1, 1, 1, 1, 1],
    });
};
