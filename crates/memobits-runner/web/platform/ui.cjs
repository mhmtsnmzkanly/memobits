module.exports = async ({ page, base, assert }) => {
    await page.route("**/logo.svg", (route) =>
        route.fulfill({
            contentType: "image/svg+xml",
            body: '<svg xmlns="http://www.w3.org/2000/svg" width="2" height="2"><rect width="2" height="2" fill="red"/></svg>',
        }),
    );
    await page.goto(base);
    const result = await page.evaluate(async () => {
        const { createBroker } = await import(new URL("broker.mjs", location.href).href);
        const root = document.createElement("section");
        document.body.append(root);
        const events = [];
        const broker = createBroker(
            root,
            {
                grants: ["ui", "ui.image", "ui.link"],
                images: { logo: "/logo.svg" },
                links: { home: "/" },
            },
            (e) => events.push(e),
        );
        const send = (op, id, parent = 0, c = 0, d = 0, text = "") =>
            broker.command({ op, args: [id, parent, c, d, 0, 0], text });
        const checks = [];
        const check = (name, value) => checks.push([name, !!value]);
        check("box", send(1, 1) === 0);
        check("form", send(6, 2, 1) === 0);
        send(4, 3, 2, 0, 0, "hello");
        send(5, 4, 2, 1);
        send(9, 5, 2, 0, 0, "notes");
        send(7, 6, 2);
        send(8, 7, 6, 1, 0, "One");
        send(8, 8, 6, 2, 0, "Two");
        send(26, 6, 0, 0, 0, "2");
        send(2, 9, 2, 0, 0, "Submit");
        send(22, 9, 0, 6, 1);
        send(3, 10, 1, 0, 0, "old");
        send(20, 10, 0, 0, 0, "new");
        send(10, 11, 1);
        send(11, 12, 11);
        send(12, 13, 12, 0, 0, "cell");
        send(13, 14, 1);
        send(14, 15, 14, 0, 0, "item");
        send(21, 1, 0, 0, 2);
        send(21, 1, 0, 4, 3);
        send(21, 1, 0, 5, -100);
        check(
            "controls",
            root.querySelector("input").value === "hello" &&
                root.querySelector("[type=checkbox]").checked &&
                root.querySelector("select").value === "2" &&
                root.querySelector("textarea").value === "notes",
        );
        check(
            "text and layout",
            root.textContent.includes("new") &&
                root.firstChild.style.display === "flex" &&
                root.firstChild.style.width === "100%",
        );
        check(
            "table list",
            root.querySelector("td").textContent === "cell" &&
                root.querySelector("li").textContent === "item",
        );
        send(23, 3, 0, 2 | 4 | 16 | 32 | 256 | 512 | 1024 | 2048);
        const input = root.querySelector("input");
        input.dispatchEvent(new Event("input", { bubbles: true }));
        input.dispatchEvent(new Event("change", { bubbles: true }));
        input.dispatchEvent(new KeyboardEvent("keydown", { key: "a" }));
        input.dispatchEvent(new PointerEvent("pointerdown", { clientX: 12, clientY: 13 }));
        input.dispatchEvent(new PointerEvent("pointermove"));
        input.dispatchEvent(new PointerEvent("pointerup"));
        input.dispatchEvent(new KeyboardEvent("keyup", { key: "a" }));
        send(23, 2, 0, 8);
        root.querySelector("form").dispatchEvent(new Event("submit", { cancelable: true }));
        check(
            "events",
            [11, 12, 14, 15, 19, 20, 21, 13].every((k) => events.some((e) => e.kind === k)),
        );
        check("image link", send(15, 16, 1, 0, 0, "logo") === 0 && send(16, 17, 1, 0, 0, "home") === 0);
        await root.querySelector("img").decode();
        check("image decoded", root.querySelector("img").naturalWidth === 2);
        send(21, 1, 0, 4, 12);
        send(21, 1, 0, 16, 1);
        check(
            "responsive grid and animation",
            root.firstChild.style.gridTemplateColumns.includes("auto-fit") &&
                !!root.firstChild.style.animation,
        );
        send(23, 3, 0, 64);
        input.dispatchEvent(new Event("touchstart"));
        send(22, 3, 0, 7, 1);
        send(23, 3, 0, 256);
        const dt = new DataTransfer();
        input.dispatchEvent(new DragEvent("dragstart", { dataTransfer: dt }));
        send(23, 10, 0, 128);
        root.querySelector("span").dispatchEvent(
            new DragEvent("drop", { dataTransfer: dt, cancelable: true }),
        );
        check(
            "touch and drag",
            events.some((e) => e.kind === 16) && events.some((e) => e.kind === 17 && e.text === "3"),
        );
        check("unknown URL denied", send(16, 18, 1, 0, 0, "https://example.org") === -1);
        check("invalid parent", send(8, 19, 1) === -2);
        check("invalid style", send(21, 1, 0, 99, 1) === -2);
        check("form validation", send(22, 2, 0, 3, 1) === 0 && root.querySelector("form").noValidate);
        check(
            "form validation reset",
            send(22, 2, 0, 3, 0) === 0 && !root.querySelector("form").noValidate,
        );
        send(24, 2);
        check("recursive release", !root.querySelector("form"));
        broker.close();
        check("close", root.children.length === 0 && broker.stats().handles === 0 && send(1, 1) === -1);
        const no = createBroker(root, { grants: [] });
        check("deny", no.command({ op: 1, args: [1, 0, 0, 0, 0, 0] }) === -1);
        no.close();
        root.remove();
        return checks;
    });
    for (const [name, ok] of result) assert.ok(ok, "UI " + name);
};
