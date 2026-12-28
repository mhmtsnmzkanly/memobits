// Run with node media.cjs, or include this suite in verify.cjs.
const assert = require("node:assert/strict");
module.exports = async ({ page, base }) => {
    await page.goto(base);
    const checks = await page.evaluate(async () => {
        const { createBroker } = await import("/broker.mjs");
        const root = document.createElement("section");
        document.body.append(root);
        const events = [],
            checks = [];
        const check = (name, ok) => checks.push([name, !!ok]);
        const broker = createBroker(
            root,
            {
                grants: ["camera", "microphone", "recording", "recording.stream", "media"],
            },
            (e) => events.push(e),
        );
        const send = (op, id, a = 0, b = 0, bytes) =>
            broker.command({
                op,
                args: [id, a, b, 0, 0, 0],
                bytes,
            });
        const failure = (reason, kind, id) => {
            const el = root.querySelector("audio,video");
            const details = el && {
                readyState: el.readyState, networkState: el.networkState,
                paused: el.paused, currentTime: el.currentTime, duration: el.duration,
                error: el.error && [el.error.code, el.error.message],
                buffered: Array.from({length: el.buffered.length}, (_, i) =>
                    [el.buffered.start(i), el.buffered.end(i)]),
                activated: navigator.userActivation.hasBeenActive,
            };
            return Error(reason + " waiting for media event " + kind + "/" + id + " " +
                JSON.stringify(details));
        };
        const wait = async (kind, id, timeout = 10000) => {
            const until = performance.now() + timeout;
            while (performance.now() < until) {
                const i = events.findIndex((e) => e.id === id && (e.kind === kind || e.kind === 41));
                if (i >= 0) {
                    const event = events.splice(i, 1)[0];
                    if (event.kind === 41 && kind !== 41)
                        throw failure("Failed with status " + event.status, kind, id);
                    return event;
                }
                await new Promise((r) => setTimeout(r, 20));
            }
            throw failure("Timed out", kind, id);
        };
        const denied = createBroker(root, { grants: [] });
        check("denied recording", denied.command({ op: 238, args: [1, 0, 0, 0, 0, 0] }) === -1);
        check("denied stream", denied.command({ op: 241, args: [1, 0, 0, 0, 0, 0] }) === -1);
        denied.close();
        const legacy = createBroker(root, { grants: ["recording", "microphone"] });
        check(
            "stream requires separate grant",
            legacy.command({ op: 238, args: [1, 0, 0, 0, 0, 0] }) === -1,
        );
        legacy.close();
        try {
            const devices = navigator.mediaDevices;
            const original = devices.getUserMedia.bind(devices);
            devices.getUserMedia = () =>
                Promise.reject(new DOMException("Denied", "NotAllowedError"));
            try {
                check("permission request accepted", send(234, 1, 0, 1) === 0);
                check("permission denial reported", (await wait(41, 1)).status !== 0);
                send(233, 1);
            } finally {
                devices.getUserMedia = original;
            }
            check("fake microphone opens", send(234, 2, 0, 1) === 0 && !!(await wait(40, 2)));
            const stream = root.querySelector("video").srcObject;
            check("meter starts", send(244, 2) === 0);
            const level = await wait(47, 2);
            check("meter bounded", level.x >= 0 && level.x <= 100);
            check("meter closes", send(245, 2) === 0);
            check("stream starts", send(238, 2) === 0);
            const first = await wait(43, 2);
            check(
                "binary chunk",
                first.status === 1 && first.bytes?.length > 0 && first.bytes.length <= 65536,
            );
            // A recorder pauses on each blob. Holding the first chunk for
            // 700 ms adds no samples, and the first blob may be mostly WebM
            // initialization data. Collect subsequent slices before testing
            // sustained backpressure and stopping with an outstanding chunk.
            const chunks = [first.bytes];
            check("wrong sequence denied", send(239, 2, 99) === -2);
            for (let sequence = 1; sequence <= 4; sequence++) {
                check("ack accepted", send(239, 2, sequence) === 0);
                const chunk = await wait(43, 2);
                check("audio sequence", chunk.status === sequence + 1);
                check("audio binary chunk", chunk.bytes?.length > 0 && chunk.bytes.length <= 65536);
                chunks.push(chunk.bytes);
            }
            await new Promise((r) => setTimeout(r, 700));
            check("one unacknowledged chunk", !events.some((e) => e.kind === 43 && e.id === 2));
            check("stop while paused", send(240, 2) === 0);
            check("final paused ack accepted", send(239, 2, chunks.length) === 0);
            let ended = false;
            for (let i = 0; i < 20 && !ended; i++) {
                const until = performance.now() + 10000;
                let event;
                while (performance.now() < until && !event) {
                    const n = events.findIndex((e) => e.id === 2 && [41, 43, 44].includes(e.kind));
                    if (n >= 0) event = events.splice(n, 1)[0];
                    else await new Promise((r) => setTimeout(r, 20));
                }
                if (!event || event.kind === 41) throw Error("Recording failed or timed out");
                if (event.kind === 44) {
                    check("audio final sequence", event.status === chunks.length);
                    ended = true;
                    break;
                }
                chunks.push(event.bytes);
                check("next sequence", event.status === chunks.length);
                send(239, 2, event.status);
            }
            check("recording ended", ended);
            check(
                "capture closes",
                send(233, 2) === 0 && stream.getTracks().every((t) => t.readyState === "ended"),
            );
            check("MSE opens", send(241, 3) === 0 && !!(await wait(40, 3)));
            check("empty append denied", send(242, 3, 0, 0, new Uint8Array()) === -4);
            check("oversized append denied", send(242, 3, 0, 0, new Uint8Array(65537)) === -4);
            for (const chunk of chunks) {
                check("append accepted", send(242, 3, 0, 0, chunk) === 0);
                check("append acknowledged", !!(await wait(45, 3)));
            }
            check("end stream", send(243, 3) === 0);
            check("play stream", send(231, 3) === 0 && !!(await wait(40, 3)));
            check("stream closes", send(233, 3) === 0);
            check("video capture opens", send(234, 5, 0, 2) === 0 && !!(await wait(40, 5)));
            check("video recording starts", send(238, 5) === 0);
            const videoFirst = await wait(43, 5);
            const videoChunks = [videoFirst.bytes];
            send(239, 5, videoFirst.status);
            const videoStart = performance.now();
            while (performance.now() - videoStart < 11000) {
                const chunk = await wait(43, 5);
                videoChunks.push(chunk.bytes);
                check("video sequence", chunk.status === videoChunks.length);
                send(239, 5, chunk.status);
            }
            check("video exceeds legacy ten seconds", performance.now() - videoStart >= 11000);
            send(240, 5);
            let videoEnded = false;
            for (let i = 0; i < 20 && !videoEnded; i++) {
                const until = performance.now() + 10000;
                let event;
                while (performance.now() < until && !event) {
                    const n = events.findIndex((e) => e.id === 5 && [41, 43, 44].includes(e.kind));
                    if (n >= 0) event = events.splice(n, 1)[0];
                    else await new Promise((r) => setTimeout(r, 20));
                }
                if (!event || event.kind === 41) throw Error("Video recording failed or timed out");
                if (event.kind === 44) {
                    videoEnded = true;
                    break;
                }
                videoChunks.push(event.bytes);
                send(239, 5, event.status);
            }
            check("video recording ended", videoEnded);
            send(233, 5);
            check("video MSE opens", send(241, 6, 0, 1) === 0 && !!(await wait(40, 6)));
            for (const chunk of videoChunks) {
                check("video append", send(242, 6, 0, 0, chunk) === 0 && !!(await wait(45, 6)));
            }
            check("video finish", send(243, 6) === 0);
            check("video play", send(231, 6) === 0 && !!(await wait(40, 6)));
            send(233, 6);
            check("second capture", send(234, 4, 0, 1) === 0 && !!(await wait(40, 4)));
            const second = root.querySelector("video").srcObject;
            send(238, 4);
            await wait(43, 4);
            send(233, 4);
            const n = events.length;
            await new Promise((r) => setTimeout(r, 500));
            check(
                "release stops tracks and callbacks",
                second.getTracks().every((t) => t.readyState === "ended") &&
                    !events.slice(n).some((e) => e.id === 4 && [41, 43, 44].includes(e.kind)),
            );
        } finally {
            broker.close();
            check("broker cleans DOM", broker.stats().handles === 0 && root.children.length === 0);
            root.remove();
        }
        return checks;
    });
    for (const [name, ok] of checks) assert.ok(ok, "media " + name);
};
if (require.main === module) {
    const http = require("node:http"),
        fs = require("node:fs"),
        path = require("node:path");
    const { chromium } = require("playwright");
    const root = process.argv[2] ? fs.realpathSync(process.argv[2]) : __dirname;
    const server = http.createServer((req, res) => {
        const name = new URL(req.url, "http://localhost").pathname.slice(1);
        if (!name)
            return res
                .writeHead(200, { "content-type": "text/html" })
                .end("<!doctype html><main></main>");
        if (!/^[a-z0-9-]+\.mjs$/.test(name)) return res.writeHead(404).end();
        try {
            res.writeHead(200, { "content-type": "text/javascript" }).end(
                fs.readFileSync(path.join(root, name)),
            );
        } catch {
            res.writeHead(404).end();
        }
    });
    (async () => {
        await new Promise((resolve) => server.listen(0, "127.0.0.1", resolve));
        const browser = await chromium.launch({
            args: ["--use-fake-device-for-media-stream", "--use-fake-ui-for-media-stream"],
        });
        try {
            const page = await browser.newPage();
            await module.exports({ page, base: "http://127.0.0.1:" + server.address().port + "/" });
            console.log("media passed", browser.version());
        } finally {
            await browser.close();
            server.close();
        }
    })().catch((error) => {
        console.error(error);
        process.exitCode = 1;
        server.close();
    });
}
