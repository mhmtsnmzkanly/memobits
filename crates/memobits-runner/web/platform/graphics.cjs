module.exports = async ({ page, base, assert }) => {
    const png = await page.evaluate(() => {
        const c = document.createElement("canvas");
        c.width = 4;
        c.height = 4;
        const g = c.getContext("2d");
        g.fillStyle = "red";
        g.fillRect(0, 0, 4, 4);
        return c.toDataURL("image/png").split(",")[1];
    });
    await page.route("**/graphic.png", (r) =>
        r.fulfill({ contentType: "image/png", body: Buffer.from(png, "base64") }),
    );
    const wav = Buffer.alloc(8044);
    wav.write("RIFF", 0);
    wav.writeUInt32LE(8036, 4);
    wav.write("WAVEfmt ", 8);
    wav.writeUInt32LE(16, 16);
    wav.writeUInt16LE(1, 20);
    wav.writeUInt16LE(1, 22);
    wav.writeUInt32LE(8000, 24);
    wav.writeUInt32LE(16000, 28);
    wav.writeUInt16LE(2, 32);
    wav.writeUInt16LE(16, 34);
    wav.write("data", 36);
    wav.writeUInt32LE(8000, 40);
    await page.route("**/silence.wav", (r) => r.fulfill({ contentType: "audio/wav", body: wav }));
    await page.goto(base);
    const clip = await page.evaluate(async () => {
        const canvas = document.createElement("canvas");
        canvas.width = 32;
        canvas.height = 32;
        const g = canvas.getContext("2d");
        g.fillStyle = "red";
        g.fillRect(0, 0, 32, 32);
        const stream = canvas.captureStream(10),
            recorder = new MediaRecorder(stream, { mimeType: "video/webm" });
        const chunks = [];
        recorder.ondataavailable = (e) => chunks.push(e.data);
        const done = new Promise((resolve) => (recorder.onstop = resolve));
        recorder.start();
        await new Promise((r) => setTimeout(r, 300));
        recorder.stop();
        await done;
        stream.getTracks().forEach((t) => t.stop());
        return [...new Uint8Array(await new Blob(chunks).arrayBuffer())];
    });
    await page.route("**/clip.webm", (r) =>
        r.fulfill({ contentType: "video/webm", body: Buffer.from(clip) }),
    );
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
                grants: [
                    "canvas",
                    "canvas.image",
                    "webgl",
                    "webgpu",
                    "media",
                    "camera",
                    "microphone",
                    "recording",
                ],
                images: { logo: "/graphic.png" },
                media: { silent: "/silence.wav", clip: "/clip.webm" },
            },
            (e) => events.push(e),
        );
        const send = (op, ...args) =>
            broker.command({ op, args: [...args, ...Array(6 - args.length).fill(0)] });
        const named = (op, id, text, ...args) =>
            broker.command({ op, args: [id, ...args, ...Array(5 - args.length).fill(0)], text });
        const wait = async (id) => {
            for (let i = 0; i < 200; i++) {
                const e = events.find((e) => e.id === id && (e.kind === 40 || e.kind === 41));
                if (e) return e;
                await new Promise((r) => setTimeout(r, 50));
            }
            return null;
        };
        check("canvas create", send(200, 1, 0, 64, 64) === 0);
        send(201, 1, 0, 0, 10, 10, 2);
        send(202, 1, 0, 0, 10, 10, 4);
        send(203, 1, 20, 20, 0, 5, 3);
        named(204, 1, "hello", 10, 30, 0);
        send(205, 1, 2, 2);
        check(
            "canvas pixels",
            root.querySelector("canvas").getContext("2d").getImageData(5, 5, 1, 1).data[3] === 255,
        );
        check("image request", named(206, 1, "logo", 0, 0) === 0);
        check("image ready", (await wait(1))?.kind === 40);
        check("unknown image", named(206, 1, "bad", 0, 0) === -1);
        send(207, 1);
        check(
            "clear",
            root.querySelector("canvas").getContext("2d").getImageData(5, 5, 1, 1).data[3] === 0,
        );
        check("webgl create", send(210, 2, 0, 64, 64) === 0);
        check("wrong source kind", send(247, 1, 2) === -2);
        check("webgl mesh", send(211, 2) === 0);
        check("shader denied", send(211, 2, 1) === -2);
        send(213, 2, -800, -800, 0);
        send(213, 2, 800, -800, 1);
        send(213, 2, 0, 800, 2);
        send(215, 2, 1);
        send(216, 2, 15, 1000, 0, 0);
        check(
            "texture upload",
            broker.command({
                op: 214,
                args: [2, 1, 1, 0, 0, 0],
                bytes: new Uint8Array([255, 0, 0, 255]),
            }) === 0,
        );
        send(211, 2);
        const gl = root.querySelectorAll("canvas")[1].getContext("webgl2"),
            pixel = new Uint8Array(4);
        gl.readPixels(32, 32, 1, 1, gl.RGBA, gl.UNSIGNED_BYTE, pixel);
        check("mesh pixel", pixel[0] > 20 && pixel[0] === pixel[1] && pixel[1] === pixel[2]);
        check("webgpu create", send(220, 3, 0, 64, 64) === 0);
        check("webgpu ready", (await wait(3))?.kind === 40);
        check("webgpu draw", send(221, 3, 4, 1000, 0, 0) === 0);

        check("audio create", named(230, 4, "silent", 0, 0) === 0);
        check("audio play", send(231, 4) === 0 && (await wait(4))?.kind === 40);
        check("audio pause", send(232, 4) === 0);
        check("video create", named(230, 5, "clip", 0, 1) === 0);
        check(
            "video playback",
            send(231, 5) === 0 &&
                (await wait(5))?.kind === 40 &&
                root.querySelector("video").videoWidth === 32,
        );
        send(232, 5);
        check("unknown media denied", named(230, 6, "bad", 0, 0) === -1);
        check("camera mic", send(234, 7, 0, 2) === 0 && (await wait(7))?.kind === 40);
        const stream =
            root.querySelector('video[src=""]')?.srcObject ||
            [...root.querySelectorAll("video")].at(-1).srcObject;
        check("camera frame", send(237, 1, 7, 0, 0, 32, 32) === 0);
        check("record start", send(235, 7) === 0);
        await new Promise((r) => setTimeout(r, 600));
        check("record stop", send(236, 7) === 0);
        let recording;
        for (let i = 0; i < 200 && !recording; i++) {
            recording = events.find((e) => e.kind === 42 && e.id === 7);
            if (!recording) await new Promise((r) => setTimeout(r, 50));
        }
        check("recorded binary", recording?.bytes?.length > 0 && recording.bytes.length <= 1048576);
        send(235, 7);
        await new Promise((r) => setTimeout(r, 300));
        const before = events.filter((e) => e.kind === 42).length;
        send(233, 7);
        await new Promise((r) => setTimeout(r, 400));
        check("release suppresses recording", events.filter((e) => e.kind === 42).length === before);
        check("tracks stopped", !!stream && stream.getTracks().every((t) => t.readyState === "ended"));
        check(
            "release",
            send(208, 1) === 0 &&
                send(212, 2) === 0 &&
                send(222, 3) === 0 &&
                send(233, 4) === 0 &&
                send(233, 5) === 0,
        );
        broker.close();
        check("closed", broker.stats().handles === 0 && root.children.length === 0);
        const denied = createBroker(root, { grants: [] });
        check(
            "denied",
            [200, 210, 220, 230, 234, 246, 247].every(
                (op) => denied.command({ op, args: [1, 0, 1, 1, 0, 0] }) === -1,
            ),
        );
        denied.close();
        const layers = createBroker(root, { grants: ["canvas"] });
        const draw = (op, ...args) =>
            layers.command({ op, args: [...args, ...Array(6 - args.length).fill(0)] });
        const sparse = [2, 0, 8, 8, 0, 0];
        delete sparse[2];
        check("missing width", layers.command({op:246, args:sparse}) === -2 && !layers.stats().handles);
        check("oversized layer", draw(246, 2, 0, 2048, 1025) === -4);
        check("large layer", draw(246, 2, 0, 2048, 1024) === 0);
        check("combined pixels", draw(200, 1, 0, 2048, 1024) === 0 && draw(246, 3, 0, 1, 1) === -4);
        draw(208, 2);
        draw(208, 1);
        check("visible canvas", draw(200, 1, 0, 32, 32) === 0);
        for (let id = 2; id <= 8; id++)
            check("hidden layer " + id, draw(246, id, 0, 4, 4) === 0);
        check("shared canvas cap", draw(246, 9, 0, 1, 1) === -4 && draw(200, 9, 0, 1, 1) === -4);
        check("detached", root.children.length === 1 && layers.stats().handles === 8);
        check("no extra image grant", draw(206, 2) === -1);
        check("no visible source", draw(247, 2, 1) === -2);
        check("no self blit", draw(247, 2, 2) === -2);
        check("no missing source", draw(247, 1, 42) === -2);
        check("coordinate bound", draw(247, 1, 2, 8193, 0) === -2);
        const g = root.querySelector("canvas").getContext("2d");
        const rgba = (x, y) => g.getImageData(x, y, 1, 1).data.join(",");
        draw(201, 2, 0, 0, 4, 4, 2);
        draw(205, 1, 1, 2);
        draw(247, 1, 2, 0, 0);
        draw(247, 1, 2, 8, 8);
        check("two stamps", rgba(1, 2) === "229,57,53,255" && rgba(9, 10) === rgba(1, 2));
        check("target translation", rgba(0, 0) === "0,0,0,0");
        draw(207, 2);
        draw(247, 1, 2, 18, 18);
        check("clear independent", rgba(19, 20) === "0,0,0,0" && rgba(1, 2) === "229,57,53,255");
        check("close layer", draw(208, 2) === 0 && draw(247, 1, 2) === -2);
        check("reuse slot", draw(246, 2, 0, 2, 2) === 0);
        layers.close();
        check("release layers", layers.stats().handles === 0 && root.children.length === 0);
        const noRecord = createBroker(root, { grants: ["camera"] });
        check("recording denied", noRecord.command({ op: 235, args: [7, 0, 0, 0, 0, 0] }) === -1);
        noRecord.close();
        root.remove();
        return checks;
    });
    const pixel = await page.evaluate(async () => {
        const { createBroker } = await import("/broker.mjs");
        const el = document.createElement("section");
        document.body.append(el);
        let ready, device, texture;
        const done = new Promise((resolve) => (ready = resolve));
        const proto = GPUCanvasContext.prototype,
            configure = proto.configure,
            current = proto.getCurrentTexture;
        proto.configure = function (config) {
            device = config.device;
            return configure.call(this, {
                ...config,
                usage: GPUTextureUsage.RENDER_ATTACHMENT | GPUTextureUsage.COPY_SRC,
            });
        };
        proto.getCurrentTexture = function () {
            texture = device.createTexture({
                size: [64, 64],
                format: navigator.gpu.getPreferredCanvasFormat(),
                usage: GPUTextureUsage.RENDER_ATTACHMENT | GPUTextureUsage.COPY_SRC,
            });
            return texture;
        };
        const broker = createBroker(el, { grants: ["webgpu"] }, (e) => ready(e));
        try {
            broker.command({ op: 220, args: [1, 0, 64, 64, 0, 0] });
            const event = await done;
            if (event.kind !== 40) throw Error("GPU initialization failed");
            broker.command({ op: 221, args: [1, 4, 1000, 0, 0, 0] });
            const buffer = device.createBuffer({
                size: 256 * 64,
                usage: GPUBufferUsage.COPY_DST | GPUBufferUsage.MAP_READ,
            });
            const encoder = device.createCommandEncoder();
            encoder.copyTextureToBuffer({ texture }, { buffer, bytesPerRow: 256 }, [64, 64]);
            device.queue.submit([encoder.finish()]);
            await buffer.mapAsync(GPUMapMode.READ);
            const pixel = [...new Uint8Array(buffer.getMappedRange(), 32 * 256 + 32 * 4, 4)];
            buffer.unmap();
            buffer.destroy();
            return pixel;
        } finally {
            proto.configure = configure;
            proto.getCurrentTexture = current;
            broker.close();
            el.remove();
        }
    });
    assert.ok(pixel[0] !== pixel[2] && (pixel[0] > 20 || pixel[2] > 20), "graphics gpu pixel " + pixel);
    for (const [name, ok] of checks) assert.ok(ok, "graphics " + name);
};
