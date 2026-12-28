const http = require("node:http");
const crypto = require("node:crypto");
module.exports = async ({ page, base, assert }) => {
    await require("./storage-scale.cjs")({ page, base, assert });
    const server = http.createServer((req, res) => {
        res.setHeader("Access-Control-Allow-Origin", "*");
        res.setHeader("Access-Control-Allow-Methods", "GET,POST,PUT,PATCH,DELETE,OPTIONS");
        res.setHeader("Access-Control-Allow-Headers", "content-type");
        if (req.method === "OPTIONS") return res.end();
        if (req.url === "/redirect") {
            res.writeHead(302, { Location: "/echo" });
            return res.end();
        }
        if (req.url === "/large") return res.end(Buffer.alloc(1048577));
        if (req.url === "/slow") return setTimeout(() => res.end("late"), 200);
        if (req.url === "/bad") return res.end(Buffer.from([255]));
        if (req.url === "/fail") {
            res.writeHead(500);
            return res.end();
        }
        const chunks = [];
        req.on("data", (x) => chunks.push(x));
        req.on("end", () => {
            res.end(chunks.length ? Buffer.concat(chunks) : req.method);
        });
    });
    const connections = new Set();
    server.on("connection", (s) => {
        connections.add(s);
        s.on("close", () => connections.delete(s));
    });
    server.on("upgrade", (req, socket) => {
        const accept = crypto
            .createHash("sha1")
            .update(req.headers["sec-websocket-key"] + "258EAFA5-E914-47DA-95CA-C5AB0DC85B11")
            .digest("base64");
        socket.write(
            "HTTP/1.1 101 Switching Protocols\r\nUpgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Accept: " +
                accept +
                "\r\n\r\n",
        );
        socket.on("error", () => {});
        socket.on("data", (buf) => {
            const op = buf[0] & 15,
                n = buf[1] & 127;
            if (op === 8) {
                socket.end(Buffer.from([0x88, 0]));
                return;
            }
            if (n >= 126 || !(buf[1] & 128) || buf.length < 6 + n) return;
            const body = Buffer.from(buf.subarray(6, 6 + n));
            for (let i = 0; i < n; i++) body[i] ^= buf[2 + (i % 4)];
            socket.write(Buffer.concat([Buffer.from([0x80 | op, n]), body]));
        });
    });
    await new Promise((r) => server.listen(0, "127.0.0.1", r));
    const origin = "http://127.0.0.1:" + server.address().port;
    try {
        const result = await page.evaluate(
            async ({ base, origin }) => {
                const { createBroker } = await import(new URL("./broker.mjs", base).href);
                const check = (v, msg) => {
                    if (!v) throw Error(msg);
                };
                const events = [],
                    root = document.createElement("div");
                document.body.append(root);
                const policy = {
                    grants: ["network", "websocket", "files", "downloads", "storage"],
                    origins: [origin],
                    endpoints: {
                        1: origin + "/echo",
                        2: origin + "/redirect",
                        3: origin + "/large",
                        4: origin + "/slow",
                        5: origin + "/bad",
                        6: origin + "/fail",
                        7: "http://example.invalid/",
                    },
                    httpMethods: {
                        1: ["GET", "POST", "PUT", "PATCH", "DELETE"],
                        2: ["GET"],
                        3: ["GET"],
                        4: ["GET"],
                        5: ["GET"],
                        6: ["GET"],
                    },
                    sockets: { 1: origin.replace("http:", "ws:") + "/socket" },
                    storage: { namespace: "test-services", keys: [1, 2, 3] },
                };
                const broker = createBroker(root, policy, (e) => events.push(e));
                const cmd = (op, args = [], text = "", bytes) =>
                    broker.command({
                        op,
                        args: [...args, ...Array(6 - args.length).fill(0)],
                        text,
                        bytes,
                    });
                const wait = async (kind, id) => {
                    for (let i = 0; i < 500; i++) {
                        const at = events.findIndex((e) => e.kind === kind && e.id === id);
                        if (at >= 0) return events.splice(at, 1)[0];
                        await new Promise((r) => setTimeout(r, 10));
                    }
                    throw Error("event timeout " + kind + "/" + id);
                };
                const done = async (id, status = 0) => {
                    const e = await wait(2, id);
                    check(e.status === status, "status " + id + " " + e.status);
                    return e;
                };
                const denied = (op, args, status) => {
                    check(cmd(op, args) === -status, "deny " + op);
                };
                denied(100, [90, 0, 7, 1000, 0], 1);
                for (let method = 0; method < 5; method++) {
                    const id = 10 + method;
                    check(cmd(100, [id, method, 1, 2000, 0], method ? "hello" : "") === 0, "http start");
                    check((await done(id)).text === (method ? "hello" : "GET"), "http body");
                }
                cmd(100, [20, 1, 1, 2000, 1], "", new Uint8Array([0, 255, 42]));
                check([...(await done(20)).bytes].join() === "0,255,42", "binary http");
                for (const [id, key, status, timeout] of [
                    [21, 2, 3, 2000],
                    [22, 3, 4, 2000],
                    [23, 4, 3, 20],
                    [24, 5, 3, 2000],
                    [25, 6, 3, 2000],
                ]) {
                    cmd(100, [id, 0, key, timeout, 0]);
                    await done(id, status);
                }
                cmd(101, [30, 1]);
                await wait(30, 30);
                check(cmd(102, [30, 0], "", new Uint8Array([1])) === -2, "socket selector");
                check(cmd(102, [30, 1], "wrong") === -2, "socket selector");
                cmd(102, [30, 0], "hello");
                check((await wait(31, 30)).text === "hello", "socket text");
                cmd(102, [30, 1], "", new Uint8Array([1, 2, 3]));
                check([...(await wait(31, 30)).bytes].join() === "1,2,3", "socket binary");
                cmd(103, [30]);
                await wait(32, 30);
                cmd(111, [40, 1, 0], "\ufeffhello");
                await done(40);
                cmd(110, [41, 1, 0]);
                check((await done(41)).text === "\ufeffhello", "storage text");
                cmd(111, [42, 2, 1], "", new Uint8Array([0, 255]));
                await done(42);
                cmd(110, [43, 2, 1]);
                check([...(await done(43)).bytes].join() === "0,255", "storage binary");
                const batch = new Uint8Array(20),
                    v = new DataView(batch.buffer);
                batch[0] = 0;
                v.setInt32(1, 1, true);
                batch[9] = 1;
                v.setInt32(10, 3, true);
                v.setUint32(14, 2, true);
                batch.set([4, 5], 18);
                cmd(114, [44], "", batch);
                await done(44);
                cmd(113, [45]);
                check((await done(45)).x === 2, "keys");
                cmd(110, [46, 1, 0]);
                await done(46, 5);
                cmd(110, [47, 3, 1]);
                check([...(await done(47)).bytes].join() === "4,5", "batch");
                denied(111, [48, 99, 0], 1);
                check(cmd(111, [48, 1, 0], "", new Uint8Array([1])) === -2, "storage selector");
                check(cmd(111, [48, 1, 1], "wrong") === -2, "storage selector");
                cmd(111, [70, 1, 1], "", new Uint8Array());
                await done(70);
                cmd(110, [71, 1, 1]);
                check((await done(71)).bytes.length === 0, "empty binary");
                denied(114, [49], 2);
                cmd(112, [50, 2]);
                await done(50);
                const rateEvents = [];
                const rate = createBroker(document.createElement("div"), policy, (e) =>
                    rateEvents.push(e),
                );
                for (let i = 0; i < 32; i++) {
                    check(
                        rate.command({ op: 100, args: [1000 + i, 0, 1, 2000, 0, 0] }) === 0,
                        "rate start",
                    );
                    for (let j = 0; !rateEvents.length && j < 200; j++)
                        await new Promise((r) => setTimeout(r, 5));
                    check(rateEvents.shift()?.status === 0, "rate completion");
                }
                check(rate.command({ op: 100, args: [1100, 0, 1, 2000, 0, 0] }) === -4, "rate limit");
                rate.close();
                const restricted = createBroker(document.createElement("div"), {}, () => {});
                for (const op of [100, 101, 102, 103, 104, 105, 106, 107, 110, 111, 112, 113, 114]) {
                    check(
                        restricted.command({ op, args: [1, 0, 1, 1000, 0, 0] }) === -1,
                        "grant denial " + op,
                    );
                }
                restricted.close();
                const button = document.createElement("button");
                button.textContent = "Choose test file";
                button.onclick = () => {
                    cmd(104, [60]);
                    check(cmd(104, [64]) === -4, "concurrent picker");
                };
                root.append(button);
                const download = document.createElement("button");
                download.textContent = "Download test file";
                download.onclick = () => cmd(106, [63], "download content");
                root.append(download);
                window.__serviceTest = { broker, root, wait, done, cmd };
                return true;
            },
            { base, origin },
        );
        assert.equal(result, true);
        const chooserPromise = page.waitForEvent("filechooser");
        await page.getByRole("button", { name: "Choose test file" }).click();
        const chooser = await chooserPromise;
        await chooser.setFiles({
            name: "upload.bin",
            mimeType: "application/octet-stream",
            buffer: Buffer.from([7, 8, 9]),
        });
        const downloadPromise = page.waitForEvent("download");
        await page.getByRole("button", { name: "Download test file" }).click();
        const download = await downloadPromise;
        assert.equal(download.suggestedFilename(), "download.bin");
        const fileResult = await page.evaluate(async () => {
            const { broker, root, done, cmd } = window.__serviceTest;
            const pick = await done(60);
            cmd(105, [61, pick.x]);
            const data = await done(61);
            cmd(100, [62, 1, 1, 2000, 1], "", data.bytes);
            const upload = await done(62);
            cmd(107, [pick.x]);
            // Suppress native dialog only for deterministic cancellation and abort tests.
            const click = HTMLInputElement.prototype.click;
            HTMLInputElement.prototype.click = function () {};
            cmd(104, [80]);
            await Promise.resolve();
            root.querySelector("input[type=file]").dispatchEvent(new Event("cancel"));
            const cancelled = await done(80, 5);
            cmd(104, [81]);
            await Promise.resolve();
            broker.close();
            if (root.querySelector("input[type=file]")) throw Error("picker leaked on close");
            HTMLInputElement.prototype.click = click;
            root.remove();
            delete window.__serviceTest;
            return [...upload.bytes];
        });
        assert.deepEqual(fileResult, [7, 8, 9]);
    } finally {
        for (const s of connections) s.destroy();
        await new Promise((r) => server.close(r));
    }
};
