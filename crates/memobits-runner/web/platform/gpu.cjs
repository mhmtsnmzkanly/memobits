// Called by verify.cjs with a Chromium page, local base URL and assert.
const policy = require("./gpu-example/policy.json");
module.exports = async ({ page, base, assert }) => {
    await page.goto(base + "test.html");
    const checks = await page.evaluate(async (policy) => {
        const { createBroker } = await import("/broker.mjs");
        const glShader = {
            vertex: `#version 300 es
layout(location=0) in vec2 position;
void main() { gl_Position=vec4(position,0.,1.); }`,
            fragment: `#version 300 es
precision mediump float;
layout(std140) uniform Tint { vec4 tint; };
uniform sampler2D image;
out vec4 color;
void main() { color=tint*texture(image,vec2(0.5)); }`,
            stride: 8,
            layout: [{ location: 0, offset: 0, components: 2 }],
            bindings: [
                { binding: 0, type: "uniform", name: "Tint" },
                { binding: 1, type: "texture", name: "image", unit: 1 },
                { binding: 2, type: "sampler", unit: 1 },
            ],
        };
        policy.gpuShaders.mesh = {
            webgl: glShader,
            webgpu: {
                code: `struct Tint { color:vec4f }
@group(0) @binding(0) var<uniform> tint:Tint;
@group(0) @binding(1) var image:texture_2d<f32>;
@group(0) @binding(2) var imageSampler:sampler;
@vertex fn vs(@location(0) pos:vec2f) -> @builtin(position) vec4f {
    return vec4f(pos,0.,1.);
}
@fragment fn fs() -> @location(0) vec4f {
    return tint.color * textureSample(image,imageSampler,vec2f(0.5));
}`,
                vertex: "vs",
                fragment: "fs",
                stride: 8,
                layout: glShader.layout,
                bindings: glShader.bindings,
            },
        };
        const root = document.createElement("section");
        document.body.append(root);
        const events = [],
            checks = [];
        const check = (n, ok) => checks.push([n, !!ok]);
        policy.limits = {gpuBufferBytes:2097152, largeSurfaces:true};
        const broker = createBroker(root, policy, (e) => events.push(e));
        const send = (op, args = [], text = "", bytes) =>
            broker.command({
                op,
                args: [...args, ...Array(6 - args.length).fill(0)],
                text,
                bytes,
            });
        const wait = async (kind, id) => {
            for (let i = 0; i < 300; i++) {
                const index = events.findIndex((x) => x.kind === kind && x.id === id);
                if (index >= 0) return events.splice(index, 1)[0];
                if (events.some((x) => x.kind === 41 && x.id === id))
                    throw Error("GPU failure " + id);
                await new Promise((r) => setTimeout(r, 50));
            }
            throw Error("GPU timeout " + kind + " " + id);
        };
        const floats = (v) => new Uint8Array(new Float32Array(v).buffer);
        try {
            check("GL surface", send(500, [1, 0, 64, 64, 0]) === 0);
            check("vertex buffer", send(501, [2, 1, 0, 24]) === 0);
            check("vertex upload", send(502, [2, 0], "", floats([-1, -1, 1, -1, 0, 1])) === 0);
            check("index buffer", send(501, [3, 1, 1, 8]) === 0);
            check(
                "index upload",
                send(502, [3, 0], "", new Uint8Array([0, 0, 1, 0, 2, 0, 0, 0])) === 0,
            );
            check("uniform buffer", send(501, [4, 1, 3, 16]) === 0);
            send(502, [4, 0], "", floats([1, 1, 1, 1]));
            check("texture", send(503, [5, 1, 1, 1], "", new Uint8Array([255, 0, 0, 255])) === 0);
            check("texture row upload", send(514, [5, 0, 1], "", new Uint8Array([255,0,0,255])) === 0);
            check("texture row bounds", send(514, [5, 1, 1], "", new Uint8Array(4)) === -2);
            check("sampler", send(504, [6, 1, 0]) === 0);
            check("pipeline", send(505, [7, 1, 3], "mesh") === 0);
            check(
                "bindings",
                send(506, [7, 0, 4]) === 0 &&
                    send(506, [7, 1, 5]) === 0 &&
                    send(506, [7, 2, 6]) === 0,
            );
            check("clear", send(512, [1, 255]) === 0);
            check("indexed draw", send(507, [7, 2, 3, 3, 0, 1]) === 0);
            const gl = root.querySelector("canvas").getContext("webgl2"),
                pixel = new Uint8Array(4);
            gl.readPixels(32, 32, 1, 1, gl.RGBA, gl.UNSIGNED_BYTE, pixel);
            check(
                "visible GL pixel",
                pixel[0] > 240 && pixel[1] < 10 && pixel[2] < 10 && pixel[3] > 240,
            );
            check("bad shader denied", send(505, [8, 1, 0], "arbitrary source") === -1);
            check("buffer overflow", send(502, [2, 24], "", new Uint8Array(4)) === -2);
            check(
                "stale release",
                send(510, [4]) === 0 &&
                    send(501, [4, 1, 3, 16]) === 0 &&
                    send(507, [7, 2, 3, 3, 0, 1]) === -2,
            );
            check(
                "texture replace",
                send(511, [5, 1, 1], "", new Uint8Array([0, 255, 0, 255])) === 0,
            );
            check("GL buffer budget", send(501,[39,1,0,2097156]) === -2);
            check("GL large buffer", send(501,[39,1,0,2097152]) === 0);
            check("GL bounded read", send(509,[39,0,1048580]) === -2);
            check("GL tail upload", send(502,[39,2097148],"",new Uint8Array([1,2,3,4])) === 0);
            check("GL tail read", send(509,[39,2097148,4]) === 0);
            check("GL tail value", (await wait(60,39)).bytes.join() === "1,2,3,4");
            check("GL large texture", send(503,[40,1,1025,2]) === 0);
            check("GL upload final row", send(514,[40,1,1],"",new Uint8Array(4100)) === 0);
            check("close surface", send(510, [1]) === 0 && broker.stats().handles === 0);
            check("GPU surface", send(500, [10, 0, 64, 64, 1]) === 0);
            await wait(40, 10);
            check("GPU pipeline", send(505, [11, 10, 0], "triangle") === 0);
            await wait(40, 11);
            check("GPU clear", send(512, [10, 255]) === 0);
            check("GPU draw", send(507, [11, 0, 0, 3, 0, 1]) === 0);
            check("GPU flush", send(513, [10]) === 0);
            await wait(61, 10);
            check(
                "GPU vertex",
                send(501, [20, 10, 0, 24]) === 0 &&
                    send(502, [20, 0], "", floats([-1, -1, 1, -1, 0, 1])) === 0,
            );
            check(
                "GPU index",
                send(501, [21, 10, 1, 8]) === 0 &&
                    send(502, [21, 0], "", new Uint8Array([0, 0, 1, 0, 2, 0, 0, 0])) === 0,
            );
            check(
                "GPU uniform",
                send(501, [22, 10, 3, 16]) === 0 &&
                    send(502, [22, 0], "", floats([1, 1, 1, 1])) === 0,
            );
            check(
                "GPU texture",
                send(503, [23, 10, 1, 1], "", new Uint8Array([255, 0, 0, 255])) === 0,
            );
            check("GPU sampler", send(504, [24, 10, 0]) === 0);
            check("GPU upload flush", send(513, [10]) === 0);
            await wait(61, 10);
            check("GPU mesh pipeline", send(505, [25, 10, 3], "mesh") === 0);
            await wait(40, 25);
            check(
                "GPU bindings",
                send(506, [25, 0, 22]) === 0 &&
                    send(506, [25, 1, 23]) === 0 &&
                    send(506, [25, 2, 24]) === 0,
            );
            check("GPU indexed draw", send(507, [25, 20, 21, 3, 0, 1]) === 0);
            check("GPU indexed flush", send(513, [10]) === 0);
            await wait(61, 10);
            check("storage", send(501, [12, 10, 4, 4]) === 0);
            check("compute pipeline", send(505, [13, 10, 0], "answer") === 0);
            await wait(40, 13);
            check("compute bind", send(506, [13, 0, 12]) === 0);
            check("dispatch limit", send(508, [13, 256, 256, 256]) === -4);
            check("dispatch", send(508, [13, 1, 1, 1]) === 0);
            check("read", send(509, [12, 0, 4]) === 0);
            const result = await wait(60, 12);
            check("compute result", result.bytes?.length === 4 && result.bytes[0] === 42);
            check("GPU buffer budget", send(501,[42,10,0,2097156]) === -2);
            check("GPU large buffer", send(501,[42,10,0,2097152]) === 0);
            check("GPU bounded read", send(509,[42,0,1048580]) === -2);
            check("GPU tail upload", send(502,[42,2097148],"",new Uint8Array([1,2,3,4])) === 0);
            check("GPU tail read", send(509,[42,2097148,4]) === 0);
            check("GPU tail value", (await wait(60,42)).bytes.join() === "1,2,3,4");
            check("GPU large texture", send(503,[43,10,1025,2]) === 0);
            check("GPU upload final row", send(514,[43,1,1],"",new Uint8Array(4100)) === 0);
            check("GPU validation", !events.some((e) => e.kind === 41));
            check("GPU release", send(510, [10]) === 0 && broker.stats().handles === 0);
            const denied = createBroker(root, { grants: [] });
            check("denied", denied.command({ op: 500, args: [20, 0, 8, 8, 0, 0] }) === -1);
            denied.close();
        } finally {
            broker.close();
            root.remove();
        }
        return checks;
    }, structuredClone(policy));
    for (const [name, ok] of checks) assert.ok(ok, "gpu " + name);
};

if (require.main === module) {
    const fs = require("node:fs"),
        path = require("node:path"),
        http = require("node:http");
    const assert = require("node:assert/strict"),
        { chromium } = require("playwright");
    const dist = process.argv[2];
    if (!dist) throw Error("usage: node gpu.cjs GPU_EXAMPLE_DIST");
    const root = fs.realpathSync(dist);
    const types = {
        ".mjs": "text/javascript",
        ".js": "text/javascript",
        ".html": "text/html",
        ".json": "application/json",
        ".wasm": "application/wasm",
        ".css": "text/css",
    };
    const server = http.createServer((req, res) => {
        const name = new URL(req.url, "http://localhost").pathname.slice(1) || "index.html";
        if (name === "test.html") {
            res.writeHead(200, { "content-type": "text/html" }).end("<!doctype html><main></main>");
            return;
        }
        if (!/^[a-zA-Z0-9_.-]+$/.test(name)) {
            res.writeHead(404).end();
            return;
        }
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
        const base = "http://127.0.0.1:" + server.address().port + "/";
        let browser;
        try {
            browser = await chromium.launch({
                headless: process.env.GPU_HEADED !== "1",
                args: [
                    "--enable-unsafe-swiftshader",
                    "--enable-unsafe-webgpu",
                    "--use-angle=swiftshader",
                    // Select the software Vulkan backend for Dawn as well as ANGLE.
                    "--enable-features=Vulkan",
                    "--use-vulkan=swiftshader",
                    "--disable-vulkan-surface",
                ],
            });
            const page = await browser.newPage({ viewport: { width: 800, height: 600 } });
            const errors = [];
            page.on("pageerror", (e) => errors.push(e.message));
            await module.exports({ page, base, assert });
            // Read actual composited pixels from a visible WebGL canvas.
            await page.goto(base + "test.html");
            await page.evaluate(async (policy) => {
                const { createBroker } = await import("/broker.mjs");
                const root = document.createElement("div");
                document.body.append(root);
                const broker = createBroker(root, policy);
                const send = (op, args, text = "") =>
                    broker.command({
                        op,
                        args: [...args, ...Array(6 - args.length).fill(0)],
                        text,
                    });
                if (
                    send(500, [100, 0, 64, 64, 0]) ||
                    send(505, [101, 100, 0], "triangle") ||
                    send(512, [100, 255]) ||
                    send(507, [101, 0, 0, 3, 0, 1])
                )
                    throw Error("GL draw failed");
                // Keep the canvas composited until the screenshot has been taken.
                window.gpuTestBroker = broker;
            }, structuredClone(policy));
            const shot = await page.locator("canvas").first().screenshot();
            const pixel = await page.evaluate(async (data) => {
                const image = await createImageBitmap(
                    new Blob([Uint8Array.from(atob(data), (c) => c.charCodeAt(0))], {
                        type: "image/png",
                    }),
                );
                const c = document.createElement("canvas");
                c.width = image.width;
                c.height = image.height;
                const g = c.getContext("2d");
                g.drawImage(image, 0, 0);
                const pixel = [...g.getImageData(c.width >> 1, c.height >> 1, 1, 1).data];
                image.close();
                return pixel;
            }, shot.toString("base64"));
            assert.ok(
                pixel[1] > 200 && pixel[0] < 30 && pixel[2] < 30,
                "visible green triangle " + pixel,
            );
            await page.evaluate(() => window.gpuTestBroker.close());
            await page.goto(base);
            await page.getByText("GPU compute: 42").waitFor({ timeout: 30000 });
            const gpuShot = await page.locator("canvas").first().screenshot();
            const gpuPixel = await page.evaluate(async (data) => {
                const image = await createImageBitmap(
                    new Blob([Uint8Array.from(atob(data), (c) => c.charCodeAt(0))], {
                        type: "image/png",
                    }),
                );
                const c = document.createElement("canvas");
                c.width = image.width;
                c.height = image.height;
                const g = c.getContext("2d");
                g.drawImage(image, 0, 0);
                const pixel = [...g.getImageData(c.width >> 1, c.height >> 1, 1, 1).data];
                image.close();
                return pixel;
            }, gpuShot.toString("base64"));
            assert.ok(
                gpuPixel[1] > 200 && gpuPixel[0] < 30 && gpuPixel[2] < 30,
                "visible WebGPU triangle " + gpuPixel,
            );
            assert.deepEqual(errors, []);
            console.log("GPU browser and compiled guest passed", browser.version());
        } finally {
            if (browser) await browser.close();
            await new Promise((resolve) => server.close(resolve));
        }
    })().catch((e) => {
        console.error(e);
        process.exitCode = 1;
    });
}
