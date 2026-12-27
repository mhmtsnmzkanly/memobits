import { ensureResponseOk } from "./http-response.mjs";
const invalid = () => {
    throw 2;
};
const deny = () => {
    throw 1;
};
const fail = () => {
    throw 3;
};
const colors = [
    "#000000",
    "#ffffff",
    "#e53935",
    "#43a047",
    "#1e88e5",
    "#fdd835",
    "#8e24aa",
    "transparent",
];
function color(i) {
    return colors[i] ?? invalid();
}
function size(w, h) {
    if (w < 1 || h < 1 || w > 2048 || h > 2048 || w * h > 2097152) throw 4;
}
function point(n) {
    if (n < -8192 || n > 8192) invalid();
    return n;
}
export function install(ctx) {
    const resources = new Map();
    let pending = 0;
    function quota(type, w = 0, h = 0) {
        const all = [...resources.values()];
        if (
            all.length >= 16 ||
            all.filter((r) => r.type === type).length >=
                ({ canvas2d: 8, webgl: 2, webgpu: 2, capture: 2, media: 4 }[type] || 1)
        )
            throw 4;
        const pixels = all.reduce(
            (n, r) => n + (r.el.tagName === "CANVAS" ? r.el.width * r.el.height : 0),
            0,
        );
        if (pixels + w * h > 4194304) throw 4;
    }
    function get(id, type) {
        const r = resources.get(id);
        if (!r || r.type !== type) invalid();
        return r;
    }
    function register(id, parent, type, el, cleanup = () => {}, layer = false) {
        quota(type);
        const r = { type, el, layer, alive: true };
        ctx.add(id, parent, layer ? "canvas-layer" : type, el, () => {
            r.alive = false;
            resources.delete(id);
            cleanup(r);
            dispose(r);
        });
        resources.set(id, r);
        return r;
    }
    function asyncTask(r, id, fn) {
        if (pending >= 8) throw 4;
        pending++;
        Promise.resolve()
            .then(() => {
                if (r.alive) return fn();
            })
            .then(() => {
                if (r.alive) ctx.emit(40, id);
            })
            .catch(() => {
                if (r.alive) ctx.emit(41, id, 3);
            })
            .finally(() => pending--);
    }
    function canvas(id, parent, w, h, type, layer = false) {
        size(w, h);
        quota(type, w, h);
        const el = document.createElement("canvas");
        el.width = w;
        el.height = h;
        return register(id, parent, type, el, undefined, layer);
    }
    const CHUNK = 65536;
    const STREAM_LIMIT = 3600000;
    // MediaRecorder timeslices are advisory. Bound both delivered chunks and
    // queued blobs, and pause capture while the consumer owns a chunk.
    function startStream(r, id) {
        if (!r.captureReady || !r.stream || r.recorder) invalid();
        if (typeof MediaRecorder === "undefined") fail();
        const mime = r.stream.getVideoTracks().length ? "video/webm" : "audio/webm";
        if (!MediaRecorder.isTypeSupported(mime)) fail();
        const recorder = new MediaRecorder(r.stream, { mimeType: mime });
        const state = {
            queue: [],
            bytes: 0,
            seq: 0,
            waiting: false,
            stopped: false,
            stopping: false,
            busy: false,
            failed: 0,
        };
        r.recorder = recorder;
        r.streaming = state;
        const stop = () => {
            state.stopping = true;
            if (recorder.state !== "inactive") recorder.stop();
        };
        const pump = async () => {
            if (!r.alive || state.busy || state.waiting) return;
            state.busy = true;
            try {
                if (state.failed) {
                    state.queue = [];
                    state.bytes = 0;
                    if (state.stopped) {
                        r.recorder = null;
                        r.streaming = null;
                        ctx.emit(41, id, state.failed);
                    }
                    return;
                }
                const blob = state.queue[0];
                if (!blob) {
                    if (state.stopped) {
                        r.recorder = null;
                        r.streaming = null;
                        ctx.emit(44, id, state.seq);
                    } else if (!state.stopping && recorder.state === "paused") recorder.resume();
                    return;
                }
                const part = blob.slice(0, CHUNK);
                const data = new Uint8Array(await part.arrayBuffer());
                if (!r.alive) return;
                if (blob.size > CHUNK) state.queue[0] = blob.slice(CHUNK);
                else state.queue.shift();
                state.bytes -= data.length;
                state.waiting = true;
                state.seq++;
                ctx.emit(43, id, state.seq, "", data);
            } catch {
                state.failed = 3;
                stop();
            } finally {
                state.busy = false;
                if (state.failed && state.stopped && r.streaming === state)
                    queueMicrotask(() => void pump());
            }
        };
        state.pump = pump;
        state.stop = stop;
        recorder.ondataavailable = (ev) => {
            if (!r.alive || !ev.data.size || state.failed) return;
            if (state.bytes + ev.data.size > 1048576) {
                state.failed = 4;
                stop();
                return;
            }
            state.queue.push(ev.data);
            state.bytes += ev.data.size;
            if (recorder.state === "recording" && !state.stopping) recorder.pause();
            void pump();
        };
        recorder.onerror = () => {
            state.failed = 3;
            stop();
        };
        recorder.onstop = () => {
            clearTimeout(r.recordTimer);
            state.stopped = true;
            void pump();
        };
        try {
            recorder.start(250);
            r.recordTimer = setTimeout(stop, STREAM_LIMIT);
        } catch (error) {
            r.recorder = null;
            r.streaming = null;
            throw error;
        }
    }
    function onceUpdate(buffer, operation) {
        return new Promise((resolve, reject) => {
            const clean = () => {
                buffer.removeEventListener("updateend", done);
                buffer.removeEventListener("error", bad);
                buffer.removeEventListener("abort", bad);
            };
            const done = () => {
                clean();
                resolve();
            };
            const bad = () => {
                clean();
                reject(Error("SourceBuffer failed"));
            };
            buffer.addEventListener("updateend", done);
            buffer.addEventListener("error", bad);
            buffer.addEventListener("abort", bad);
            try {
                operation();
            } catch (error) {
                clean();
                reject(error);
            }
        });
    }
    function openStream(id, parent, format) {
        const types = ['audio/webm; codecs="opus"', 'video/webm; codecs="vp8,opus"'];
        if (!Number.isInteger(format) || format < 0 || format >= types.length) invalid();
        if (typeof MediaSource === "undefined" || !MediaSource.isTypeSupported(types[format]))
            fail();
        if (pending >= 8) throw 4;
        const el = document.createElement(format ? "video" : "audio");
        el.controls = true;
        const r = register(id, parent, "media", el);
        const source = new MediaSource();
        r.source = source;
        r.objectURL = URL.createObjectURL(source);
        source.addEventListener(
            "sourceopen",
            () => {
                if (!r.alive) return;
                try {
                    r.buffer = source.addSourceBuffer(types[format]);
                    ctx.emit(40, id);
                } catch {
                    ctx.emit(41, id, 3);
                }
            },
            { once: true },
        );
        el.src = r.objectURL;
    }
    function command(op, args, text = "", bytes) {
        const [id, a, b, c, d, e] = args;
        if ((op >= 200 && op <= 207) || op === 246 || op === 247) {
            ctx.need("canvas");
            if (op === 200 || op === 246) {
                if (op === 246 && a !== 0) invalid();
                const r = canvas(id, a, b, c, "canvas2d", op === 246);
                r.ctx = r.el.getContext("2d");
                if (!r.ctx) {
                    ctx.release(id);
                    fail();
                }
                return 0;
            }
            const r = get(id, "canvas2d"),
                g = r.ctx;
            if (op === 201) {
                g.fillStyle = color(e);
                g.fillRect(point(a), point(b), point(c), point(d));
            } else if (op === 202) {
                g.strokeStyle = color(e);
                g.beginPath();
                g.moveTo(point(a), point(b));
                g.lineTo(point(c), point(d));
                g.stroke();
            } else if (op === 203) {
                if (d < 0 || d > 4096) invalid();
                g.fillStyle = color(e);
                g.beginPath();
                g.arc(point(a), point(b), d, 0, Math.PI * 2);
                g.fill();
            } else if (op === 204) {
                g.fillStyle = color(c);
                g.font = "16px sans-serif";
                g.fillText(text, point(a), point(b));
            } else if (op === 205) {
                g.setTransform(1, 0, 0, 1, point(a), point(b));
            } else if (op === 206) {
                ctx.need("canvas.image");
                const target =
                    ctx.policy.images && Object.hasOwn(ctx.policy.images, text)
                        ? ctx.policy.images[text]
                        : null;
                if (typeof target !== "string") deny();
                const url = new URL(target, location.href);
                if (
                    url.origin !== location.origin ||
                    url.username ||
                    url.password ||
                    !["http:", "https:"].includes(url.protocol)
                )
                    deny();
                point(a);
                point(b);
                const controller = new AbortController();
                if (!r.loads) r.loads = new Set();
                if (pending >= 8) throw 4;
                r.loads.add(controller);
                asyncTask(r, id, async () => {
                    try {
                        const response = await fetch(url, {
                            redirect: "error",
                            credentials: "same-origin",
                            signal: controller.signal,
                        });
                        await ensureResponseOk(response);
                        if (!response.body) fail();
                        const reader = response.body.getReader(),
                            chunks = [];
                        let total = 0;
                        for (;;) {
                            const { done, value } = await reader.read();
                            if (done) break;
                            total += value.length;
                            if (total > 4194304) {
                                await reader.cancel();
                                throw 4;
                            }
                            chunks.push(value);
                        }
                        const image = await createImageBitmap(
                            new Blob(chunks, { type: response.headers.get("content-type") || "" }),
                        );
                        try {
                            if (image.width * image.height > 4194304) throw 4;
                            if (r.alive) g.drawImage(image, a, b);
                        } finally {
                            image.close();
                        }
                    } finally {
                        r.loads.delete(controller);
                    }
                });
            } else if (op === 207) {
                g.setTransform(1, 0, 0, 1, 0, 0);
                g.clearRect(0, 0, r.el.width, r.el.height);
            } else if (op === 247) {
                const source = get(a, "canvas2d");
                if (!source.layer || source === r) invalid();
                g.drawImage(source.el, point(b), point(c));
            }
            return 0;
        }
        if (op === 210) {
            ctx.need("webgl");
            const r = canvas(id, a, b, c, "webgl");
            const gl = r.el.getContext("webgl2");
            if (!gl) {
                ctx.release(id);
                fail();
            }
            r.gl = gl;
            try {
                const shaders = [];
                const compile = (type, src) => {
                    const s = gl.createShader(type);
                    shaders.push(s);
                    gl.shaderSource(s, src);
                    gl.compileShader(s);
                    if (!gl.getShaderParameter(s, gl.COMPILE_STATUS)) fail();
                    return s;
                };
                const program = gl.createProgram();
                r.program = program;
                gl.attachShader(
                    program,
                    compile(
                        gl.VERTEX_SHADER,
                        `#version 300 es
          in vec2 pos; in vec2 uv; out vec2 texcoord;
          void main(){texcoord=uv;gl_Position=vec4(pos,0.,1.);}`,
                    ),
                );
                gl.attachShader(
                    program,
                    compile(
                        gl.FRAGMENT_SHADER,
                        `#version 300 es
          precision mediump float; in vec2 texcoord; uniform sampler2D image; uniform bool gray; out vec4 result;
          void main(){result=texture(image,texcoord); if(gray){float v=dot(result.rgb,vec3(0.299,0.587,0.114));result=vec4(v,v,v,result.a);}}`,
                    ),
                );
                gl.linkProgram(program);
                for (const s of shaders) gl.deleteShader(s);
                if (!gl.getProgramParameter(program, gl.LINK_STATUS)) fail();
                r.vertices = [
                    -1, -1, 0, 0, 1, -1, 1, 0, -1, 1, 0, 1, -1, 1, 0, 1, 1, -1, 1, 0, 1, 1, 1, 1,
                ];
                r.count = 6;
                r.shader = 0;
                r.transform = [0, 1000, 0, 0];
                r.buffer = gl.createBuffer();
                gl.bindBuffer(gl.ARRAY_BUFFER, r.buffer);
                gl.bufferData(
                    gl.ARRAY_BUFFER,
                    new Float32Array([
                        -1, -1, 0, 0, 1, -1, 1, 0, -1, 1, 0, 1, -1, 1, 0, 1, 1, -1, 1, 0, 1, 1, 1,
                        1,
                    ]),
                    gl.STATIC_DRAW,
                );
                r.texture = gl.createTexture();
                gl.bindTexture(gl.TEXTURE_2D, r.texture);
                gl.texImage2D(
                    gl.TEXTURE_2D,
                    0,
                    gl.RGBA,
                    2,
                    2,
                    0,
                    gl.RGBA,
                    gl.UNSIGNED_BYTE,
                    new Uint8Array([
                        255, 0, 0, 255, 0, 255, 0, 255, 0, 0, 255, 255, 255, 255, 255, 255,
                    ]),
                );
                gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MIN_FILTER, gl.NEAREST);
                gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MAG_FILTER, gl.NEAREST);
                r.el.addEventListener("webglcontextlost", (r.lost = () => ctx.emit(41, id, 3)));
            } catch (err) {
                ctx.release(id);
                throw err;
            }
            return 0;
        }
        if (op === 211) {
            ctx.need("webgl");
            const r = get(id, "webgl"),
                gl = r.gl;
            if (a !== 0) invalid();
            if (gl.isContextLost()) fail();
            gl.viewport(0, 0, r.el.width, r.el.height);
            gl.useProgram(r.program);
            gl.bindBuffer(gl.ARRAY_BUFFER, r.buffer);
            const [angle, scale, tx, ty] = r.transform,
                rad = (angle * Math.PI) / 180;
            const vertices = new Float32Array(r.vertices);
            for (let i = 0; i < vertices.length; i += 4) {
                const x = (vertices[i] * scale) / 1000,
                    y = (vertices[i + 1] * scale) / 1000;
                vertices[i] = x * Math.cos(rad) - y * Math.sin(rad) + tx / 1000;
                vertices[i + 1] = x * Math.sin(rad) + y * Math.cos(rad) + ty / 1000;
            }
            gl.bufferData(gl.ARRAY_BUFFER, vertices, gl.DYNAMIC_DRAW);
            gl.uniform1i(gl.getUniformLocation(r.program, "gray"), r.shader);
            for (const [name, offset] of [
                ["pos", 0],
                ["uv", 8],
            ]) {
                const loc = gl.getAttribLocation(r.program, name);
                gl.enableVertexAttribArray(loc);
                gl.vertexAttribPointer(loc, 2, gl.FLOAT, false, 16, offset);
            }
            gl.bindTexture(gl.TEXTURE_2D, r.texture);
            gl.drawArrays(gl.TRIANGLES, 0, r.count);
            return 0;
        }
        if (op === 213) {
            ctx.need("webgl");
            const r = get(id, "webgl");
            if (c < 0 || c > 2 || a < -2000 || a > 2000 || b < -2000 || b > 2000) invalid();
            if (r.count !== 3) {
                r.vertices = [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1];
                r.count = 3;
            }
            r.vertices[c * 4] = a / 1000;
            r.vertices[c * 4 + 1] = b / 1000;
            return 0;
        }
        if (op === 214) {
            ctx.need("webgl");
            const r = get(id, "webgl");
            if (
                a < 1 ||
                b < 1 ||
                a > 512 ||
                b > 512 ||
                !(bytes instanceof Uint8Array) ||
                bytes.length !== a * b * 4
            )
                invalid();
            const gl = r.gl;
            gl.bindTexture(gl.TEXTURE_2D, r.texture);
            gl.texImage2D(gl.TEXTURE_2D, 0, gl.RGBA, a, b, 0, gl.RGBA, gl.UNSIGNED_BYTE, bytes);
            return 0;
        }
        if (op === 215) {
            ctx.need("webgl");
            const r = get(id, "webgl");
            if (a !== 0 && a !== 1) invalid();
            r.shader = a;
            return 0;
        }
        if (op === 216) {
            ctx.need("webgl");
            const r = get(id, "webgl");
            if (
                a < -360 ||
                a > 360 ||
                b < 0 ||
                b > 4000 ||
                c < -4000 ||
                c > 4000 ||
                d < -4000 ||
                d > 4000
            )
                invalid();
            r.transform = [a, b, c, d];
            return 0;
        }
        if (op === 220) {
            ctx.need("webgpu");
            if (pending >= 8) throw 4;
            const r = canvas(id, a, b, c, "webgpu");
            asyncTask(r, id, async () => {
                if (!navigator.gpu) fail();
                const adapter = await navigator.gpu.requestAdapter();
                if (!adapter) fail();
                const device = await adapter.requestDevice();
                if (!r.alive) {
                    device.destroy();
                    return;
                }
                r.device = device;
                const context = r.el.getContext("webgpu");
                if (!context) fail();
                r.gpu = context;
                const format = navigator.gpu.getPreferredCanvasFormat();
                context.configure({ device, format, alphaMode: "opaque" });
                const module = device.createShaderModule({
                    code: `struct Params { color:vec4f, transform:vec4f };
          @group(0) @binding(0) var<uniform> params:Params;
          @vertex fn vs(@builtin(vertex_index) i:u32)->@builtin(position) vec4f {
            var p=array<vec2f,3>(vec2f(0.,0.8),vec2f(-0.8,-0.8),vec2f(0.8,-0.8));
            return vec4f(p[i]*params.transform.x+params.transform.yz,0.,1.);
          } @fragment fn fs()->@location(0) vec4f { return params.color; }`,
                });
                r.pipeline = await device.createRenderPipelineAsync({
                    layout: "auto",
                    vertex: { module, entryPoint: "vs" },
                    fragment: { module, entryPoint: "fs", targets: [{ format }] },
                    primitive: { topology: "triangle-list" },
                });
                if (!r.alive) return;
                r.uniform = device.createBuffer({
                    size: 32,
                    usage: GPUBufferUsage.UNIFORM | GPUBufferUsage.COPY_DST,
                });
                r.bind = device.createBindGroup({
                    layout: r.pipeline.getBindGroupLayout(0),
                    entries: [{ binding: 0, resource: { buffer: r.uniform } }],
                });
            });
            return 0;
        }
        if (op === 221) {
            ctx.need("webgpu");
            const r = get(id, "webgpu");
            if (!r.pipeline) fail();
            const palette = [
                [0, 0, 0],
                [1, 1, 1],
                [0.9, 0.2, 0.2],
                [0.2, 0.7, 0.2],
                [0.1, 0.5, 0.9],
                [1, 0.8, 0.1],
                [0.6, 0.2, 0.7],
            ];
            if (!palette[a] || b < 0 || b > 2000 || c < -2000 || c > 2000 || d < -2000 || d > 2000)
                invalid();
            r.device.queue.writeBuffer(
                r.uniform,
                0,
                new Float32Array([...palette[a], 1, b === 0 ? 1 : b / 1000, c / 1000, d / 1000, 0]),
            );
            const encoder = r.device.createCommandEncoder();
            const pass = encoder.beginRenderPass({
                colorAttachments: [
                    {
                        view: r.gpu.getCurrentTexture().createView(),
                        clearValue: { r: 0, g: 0, b: 0, a: 1 },
                        loadOp: "clear",
                        storeOp: "store",
                    },
                ],
            });
            pass.setPipeline(r.pipeline);
            pass.setBindGroup(0, r.bind);
            pass.draw(3);
            pass.end();
            r.device.queue.submit([encoder.finish()]);
            return 0;
        }
        if (op === 230) {
            ctx.need("media");
            const target =
                ctx.policy.media && Object.hasOwn(ctx.policy.media, text)
                    ? ctx.policy.media[text]
                    : null;
            if (typeof target !== "string") deny();
            const url = new URL(target, location.href);
            if (
                url.origin !== location.origin ||
                url.username ||
                url.password ||
                !["http:", "https:"].includes(url.protocol)
            )
                deny();
            if (b !== 0 && b !== 1) invalid();
            const el = document.createElement(b === 0 ? "audio" : "video");
            el.controls = true;
            el.preload = "none";
            el.src = url.href;
            register(id, a, "media", el);
            return 0;
        }
        if (op === 234) {
            if (pending >= 8) throw 4;
            if (b !== 0 && b !== 1 && b !== 2) invalid();
            if (b !== 1) ctx.need("camera");
            if (b !== 0) ctx.need("microphone");
            const el = document.createElement("video");
            el.muted = true;
            el.autoplay = true;
            el.playsInline = true;
            const r = register(id, a, "capture", el);
            asyncTask(r, id, async () => {
                if (!navigator.mediaDevices) fail();
                const stream = await navigator.mediaDevices.getUserMedia({
                    video: b !== 1,
                    audio: b !== 0,
                });
                if (!r.alive) {
                    stream.getTracks().forEach((t) => t.stop());
                    return;
                }
                r.stream = stream;
                try {
                    el.srcObject = stream;
                    await el.play();
                    if (r.alive) r.captureReady = true;
                } catch (error) {
                    stream.getTracks().forEach((track) => track.stop());
                    if (r.stream === stream) r.stream = null;
                    if (el.srcObject === stream) el.srcObject = null;
                    throw error;
                }
            });
            return 0;
        }
        if (op === 235) {
            ctx.need("recording");
            const r = get(id, "capture");
            if (!r.captureReady || !r.stream || r.recorder) invalid();
            if (typeof MediaRecorder === "undefined") fail();
            const video = r.stream.getVideoTracks().length > 0;
            const mime = video ? "video/webm" : "audio/webm";
            if (!MediaRecorder.isTypeSupported(mime)) fail();
            const recorder = new MediaRecorder(r.stream, { mimeType: mime });
            r.recorder = recorder;
            let chunks = [],
                length = 0,
                overflow = false;
            const stop = () => {
                if (recorder.state !== "inactive") recorder.stop();
            };
            recorder.ondataavailable = (ev) => {
                if (!r.alive) return;
                length += ev.data.size;
                if (length > 1048576) {
                    overflow = true;
                    chunks = [];
                    stop();
                    return;
                }
                if (!overflow) chunks.push(ev.data);
            };
            recorder.onerror = () => {
                overflow = true;
                stop();
            };
            recorder.onstop = async () => {
                clearTimeout(r.recordTimer);
                r.recordTimer = null;
                r.recorder = null;
                if (!r.alive) return;
                try {
                    if (overflow) throw 4;
                    const data = new Uint8Array(
                        await new Blob(chunks, { type: mime }).arrayBuffer(),
                    );
                    if (r.alive) ctx.emit(42, id, 0, "", data);
                } catch (error) {
                    if (r.alive) ctx.emit(41, id, error === 4 ? 4 : 3);
                }
            };
            try {
                recorder.start(250);
                r.recordTimer = setTimeout(stop, 10000);
            } catch (error) {
                r.recorder = null;
                throw error;
            }
            return 0;
        }
        if (op === 236) {
            ctx.need("recording");
            const r = get(id, "capture");
            if (!r.recorder || r.recorder.state === "inactive") invalid();
            r.recorder.stop();
            return 0;
        }
        if (op === 238) {
            ctx.need("recording");
            ctx.need("recording.stream");
            startStream(get(id, "capture"), id);
            return 0;
        }
        if (op === 239) {
            ctx.need("recording");
            ctx.need("recording.stream");
            const r = get(id, "capture"),
                state = r.streaming;
            if (!state || !state.waiting || a !== state.seq) invalid();
            state.waiting = false;
            queueMicrotask(() => void state.pump());
            return 0;
        }
        if (op === 240) {
            ctx.need("recording");
            ctx.need("recording.stream");
            const state = get(id, "capture").streaming;
            if (!state || state.stopping) invalid();
            state.stop();
            return 0;
        }
        if (op === 241) {
            ctx.need("media");
            openStream(id, a, b);
            return 0;
        }
        if (op === 242) {
            ctx.need("media");
            const r = get(id, "media");
            if (!r.source || !r.buffer || r.source.readyState !== "open") invalid();
            if (r.appending || r.buffer.updating) throw 4;
            if (!(bytes instanceof Uint8Array) || !bytes.length || bytes.length > CHUNK) throw 4;
            const ranges = r.buffer.buffered;
            if (ranges.length && ranges.end(ranges.length - 1) - r.el.currentTime > 30) throw 4;
            if (pending >= 8) throw 4;
            r.appending = true;
            pending++;
            (async () => {
                try {
                    const old = r.el.currentTime - 10;
                    if (old > 0 && r.buffer.buffered.length && r.buffer.buffered.start(0) < old)
                        await onceUpdate(r.buffer, () => r.buffer.remove(0, old));
                    if (!r.alive) return;
                    await onceUpdate(r.buffer, () => r.buffer.appendBuffer(bytes));
                    if (r.alive) ctx.emit(45, id);
                } catch {
                    if (r.alive) ctx.emit(41, id, 3);
                } finally {
                    r.appending = false;
                    pending--;
                }
            })();
            return 0;
        }
        if (op === 243) {
            ctx.need("media");
            const r = get(id, "media");
            if (!r.source || r.source.readyState !== "open" || !r.buffer) invalid();
            if (r.appending || r.buffer.updating) throw 4;
            r.source.endOfStream();
            return 0;
        }
        if (op === 244) {
            ctx.need("microphone");
            const r = get(id, "capture");
            if (!r.captureReady || !r.stream?.getAudioTracks().length || r.meter) invalid();
            const AudioContextClass = globalThis.AudioContext;
            if (!AudioContextClass) fail();
            const audio = new AudioContextClass();
            try {
                const source = audio.createMediaStreamSource(r.stream);
                const analyser = audio.createAnalyser();
                analyser.fftSize = 256;
                source.connect(analyser);
                const data = new Uint8Array(analyser.fftSize);
                const meter = { audio, source, analyser, timer: null };
                r.meter = meter;
                void audio
                    .resume()
                    .then(() => {
                        if (!r.alive || r.meter !== meter) return;
                        meter.timer = setInterval(() => {
                            analyser.getByteTimeDomainData(data);
                            let sum = 0;
                            for (const sample of data) sum += ((sample - 128) / 128) ** 2;
                            const level = Math.min(
                                100,
                                Math.round(Math.sqrt(sum / data.length) * 200),
                            );
                            ctx.emit(47, id, 0, "", undefined, level, 0);
                        }, 500);
                    })
                    .catch(() => {
                        if (r.alive && r.meter === meter) ctx.emit(41, id, 3);
                    });
            } catch (error) {
                void audio.close();
                throw error;
            }
            return 0;
        }
        if (op === 245) {
            ctx.need("microphone");
            const r = get(id, "capture");
            if (!r.meter) invalid();
            closeMeter(r);
            return 0;
        }
        if (op === 237) {
            ctx.need("canvas");
            const canvas = get(id, "canvas2d"),
                capture = get(a, "capture");
            if (!capture.captureReady || !capture.stream?.getVideoTracks().length || capture.el.readyState < 2) fail();
            canvas.ctx.drawImage(capture.el, point(b), point(c), point(d), point(e));
            return 0;
        }
        if (op === 231 || op === 232) {
            ctx.need("media");
            const r = get(id, "media");
            if (op === 231) asyncTask(r, id, () => r.el.play());
            else r.el.pause();
            return 0;
        }
        if (op === 208 || op === 212 || op === 222 || op === 233) {
            const types = {
                208: ["canvas2d"],
                212: ["webgl"],
                222: ["webgpu"],
                233: ["media", "capture"],
            };
            const r = resources.get(id);
            if (!r || !types[op].includes(r.type)) invalid();
            ctx.release(id);
            return 0;
        }
        invalid();
    }
    // Resource cleanup also runs when an ancestor or the whole broker closes.
    function closeMeter(r) {
        if (!r.meter) return;
        const m = r.meter;
        r.meter = null;
        clearInterval(m.timer);
        m.source.disconnect();
        m.analyser.disconnect();
        void m.audio.close().catch(() => {});
    }
    function dispose(r) {
        closeMeter(r);
        if (r.layer) r.el.width = 0;
        if (r.gl) {
            const gl = r.gl;
            r.el.removeEventListener("webglcontextlost", r.lost);
            gl.deleteBuffer(r.buffer);
            gl.deleteTexture(r.texture);
            gl.deleteProgram(r.program);
            gl.getExtension("WEBGL_lose_context")?.loseContext();
        }
        r.uniform?.destroy();
        r.gpu?.unconfigure();
        r.device?.destroy();
        for (const controller of r.loads || []) controller.abort();
        clearTimeout(r.recordTimer);
        if (r.objectURL) URL.revokeObjectURL(r.objectURL);
        if (r.source && r.buffer && r.buffer.updating) {
            try {
                r.buffer.abort();
            } catch {}
        }
        if (r.recorder) {
            r.recorder.ondataavailable = null;
            r.recorder.onstop = null;
            r.recorder.onerror = null;
            if (r.recorder.state !== "inactive") r.recorder.stop();
            r.recorder = null;
        }
        r.stream?.getTracks().forEach((t) => t.stop());
        if (r.type === "media" || r.type === "capture") {
            r.el.pause();
            r.el.srcObject = null;
            r.el.removeAttribute("src");
            r.el.load();
        }
    }
    return { command, close() {} };
}
