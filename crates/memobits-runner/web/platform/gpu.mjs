// Bounded GPU commands. Shader source comes exclusively from trusted host policy.
const invalid = () => {
        throw 2;
    },
    fail = () => {
        throw 3;
    },
    limit = () => {
        throw 4;
    };
const integer = (n, lo, hi) => {
    if (!Number.isInteger(n) || n < lo || n > hi) invalid();
    return n;
};
export function install(ctx) {
    const records = new Map();
    const gpuBytes = ctx.policy.limits?.gpuBytes ?? 64 * 1024 * 1024;
    if (!Number.isSafeInteger(gpuBytes) || gpuBytes < 1 || gpuBytes > 256 * 1024 * 1024) throw 2;
    const bufferBytes = ctx.policy.limits?.gpuBufferBytes ?? 1048576;
    if (!Number.isSafeInteger(bufferBytes) || bufferBytes < 4 || bufferBytes > 16 * 1048576) throw 2;
    let allocated = 0,
        pending = 0,
        submissions = 0;
    function get(id, type, device) {
        const r = records.get(id);
        if (!r || (type && r.type !== type) || (device && r.device !== device)) invalid();
        return r;
    }
    function surface(id) {
        return get(id, "surface");
    }
    function reserve(cost) {
        if (records.size >= 64 || allocated + cost > gpuBytes) limit();
    }
    function register(id, type, device, cost, el, dispose) {
        reserve(cost);
        const r = { id, type, device, cost, alive: true };
        ctx.add(id, 0, "gpu-resource", el, () => {
            r.alive = false;
            records.delete(id);
            allocated -= cost;
            device?.children.delete(id);
            try {
                dispose(r);
            } catch {}
        });
        records.set(id, r);
        allocated += cost;
        device?.children.add(id);
        return r;
    }
    function task(r, fn, notify = true, immediate = false) {
        if (pending >= 8) limit();
        pending++;
        // Readback must submit its copy before a later command can write.
        const work = immediate
            ? (async () => (r.alive ? fn() : undefined))()
            : Promise.resolve().then(() => (r.alive ? fn() : undefined));
        work.then(() => {
                if (r.alive && notify) ctx.emit(40, r.id);
            })
            .catch((e) => {
                if (r.alive) ctx.emit(41, r.id, [1, 2, 3, 4].includes(e) ? e : 3);
            })
            .finally(() => pending--);
    }
    function submit(s, id, work) {
        if (submissions >= 4) limit();
        const dev = s.deviceGPU,
            source = records.get(id);
        const report = () => {
            if (s.alive && source?.alive && records.get(id) === source) ctx.emit(41, id, 3);
        };
        dev.pushErrorScope("validation");
        let error;
        try {
            work();
        } catch (e) {
            error = e;
        }
        submissions++;
        Promise.all([dev.popErrorScope(), dev.queue.onSubmittedWorkDone()])
            .then(([validation]) => {
                if (validation) report();
            })
            .catch(report)
            .finally(() => submissions--);
        if (error) throw error;
    }
    function placeholder() {
        return document.createComment("gpu resource");
    }
    function destroy(r) {
        for (const child of [...r.children]) if (records.has(child)) ctx.release(child);
        r.depth?.destroy();
        r.gpu?.unconfigure();
        r.deviceGPU?.destroy();
        r.gl?.getExtension("WEBGL_lose_context")?.loseContext();
    }
    function compile(gl, desc) {
        const program = gl.createProgram(),
            shaders = [];
        try {
            for (const [kind, src] of [
                [gl.VERTEX_SHADER, desc.vertex],
                [gl.FRAGMENT_SHADER, desc.fragment],
            ]) {
                if (typeof src !== "string" || src.length > 65536) invalid();
                const shader = gl.createShader(kind);
                shaders.push(shader);
                gl.shaderSource(shader, src);
                gl.compileShader(shader);
                if (!gl.getShaderParameter(shader, gl.COMPILE_STATUS)) fail();
                gl.attachShader(program, shader);
            }
            gl.linkProgram(program);
            if (!gl.getProgramParameter(program, gl.LINK_STATUS)) fail();
            return program;
        } catch (e) {
            gl.deleteProgram(program);
            throw e;
        } finally {
            shaders.forEach((s) => gl.deleteShader(s));
        }
    }
    function shader(key) {
        ctx.need("gpu.shader");
        if (!Object.hasOwn(ctx.policy.gpuShaders || {}, key)) throw 1;
        return ctx.policy.gpuShaders[key];
    }
    function command(op, args, text = "", bytes) {
        const [id, a, b, c, d, e] = args;
        if (op === 500) {
            const backend = integer(d, 0, 1);
            ctx.need(backend ? "gpu.webgpu" : "gpu.webgl");
            integer(b, 1, 2048);
            integer(c, 1, 2048);
            if (b * c > 2097152) limit();
            if ([...records.values()].filter((x) => x.type === "surface").length >= 4) limit();
            const cost = b * c * 8;
            reserve(cost);
            const el = document.createElement("canvas");
            el.width = b;
            el.height = c;
            const r = { children: new Set(), backend, el, width: b, height: c, alive: true };
            // Surface itself is a DOM resource, while its children use broker handles.
            reserve(cost);
            ctx.add(id, a, "gpu-surface", el, () => {
                r.alive = false;
                records.delete(id);
                allocated -= cost;
                destroy(r);
            });
            r.id = id;
            r.type = "surface";
            records.set(id, r);
            allocated += cost;
            if (!backend) {
                try {
                    r.gl = el.getContext("webgl2");
                    if (!r.gl) fail();
                } catch (err) {
                    ctx.release(id);
                    throw err;
                }
            }
            if (backend) {
                try {
                    task(r, async () => {
                        if (!navigator.gpu) fail();
                        const adapter = await navigator.gpu.requestAdapter();
                        if (!adapter) fail();
                        const dev = await adapter.requestDevice();
                        if (!r.alive) {
                            dev.destroy();
                            return;
                        }
                        r.deviceGPU = dev;
                        r.gpu = el.getContext("webgpu");
                        if (!r.gpu) fail();
                        r.format = navigator.gpu.getPreferredCanvasFormat();
                        r.gpu.configure({ device: dev, format: r.format, alphaMode: "opaque" });
                        r.depth = dev.createTexture({
                            size: [b, c],
                            format: "depth24plus",
                            usage: GPUTextureUsage.RENDER_ATTACHMENT,
                        });
                        r.ready = true;
                        dev.lost.then(() => {
                            if (r.alive) {
                                r.ready = false;
                                ctx.emit(41, id, 3);
                            }
                        });
                    });
                } catch (err) {
                    ctx.release(id);
                    throw err;
                }
            } else r.ready = true;
            return 0;
        }
        if (op === 501) {
            const s = surface(a);
            if (!s.ready) fail();
            // 0 vertex, 1 index16, 2 index32, 3 uniform, 4 storage.
            const kind = integer(b, 0, 4),
                size = integer(c, 4, bufferBytes);
            if (size % 4 || (kind === 3 && size > 65536)) invalid();
            if (kind === 4 && !s.backend) invalid();
            if (kind === 4) ctx.need("gpu.compute");
            reserve(size);
            let obj;
            if (s.backend) {
                const usage = [
                    GPUBufferUsage.VERTEX,
                    GPUBufferUsage.INDEX,
                    GPUBufferUsage.INDEX,
                    GPUBufferUsage.UNIFORM,
                    GPUBufferUsage.STORAGE,
                ][kind];
                obj = s.deviceGPU.createBuffer({
                    size,
                    usage: usage | GPUBufferUsage.COPY_DST | GPUBufferUsage.COPY_SRC,
                });
            } else {
                const gl = s.gl;
                obj = gl.createBuffer();
                const target = kind === 1 || kind === 2 ? gl.ELEMENT_ARRAY_BUFFER : gl.ARRAY_BUFFER;
                gl.bindBuffer(target, obj);
                gl.bufferData(target, size, gl.DYNAMIC_DRAW);
            }
            try {
                const r = register(id, "buffer", s, size, placeholder(), () => {
                    if (s.backend) obj.destroy();
                    else s.gl.deleteBuffer(obj);
                });
                Object.assign(r, { obj, kind, size });
            } catch (err) {
                if (s.backend) obj.destroy();
                else s.gl.deleteBuffer(obj);
                throw err;
            }
            return 0;
        }
        if (op === 502) {
            const r = get(id, "buffer"),
                s = r.device;
            integer(a, 0, r.size);
            if (
                !(bytes instanceof Uint8Array) ||
                !bytes.length ||
                a % 4 ||
                bytes.length % 4 ||
                a + bytes.length > r.size
            )
                invalid();
            if (s.backend) submit(s, id, () => s.deviceGPU.queue.writeBuffer(r.obj, a, bytes));
            else {
                const gl = s.gl,
                    target =
                        r.kind === 1 || r.kind === 2 ? gl.ELEMENT_ARRAY_BUFFER : gl.ARRAY_BUFFER;
                gl.bindBuffer(target, r.obj);
                gl.bufferSubData(target, a, bytes);
            }
            return 0;
        }
        if (op === 503) {
            const s = surface(a);
            if (!s.ready) fail();
            integer(b, 1, ctx.policy.limits?.largeSurfaces === true ? 2048 : 1024);
            integer(c, 1, ctx.policy.limits?.largeSurfaces === true ? 2048 : 1024);
            const size = b * c * 4;
            reserve(size);
            if (bytes && bytes.length && bytes.length !== size) invalid();
            let obj;
            if (s.backend) {
                obj = s.deviceGPU.createTexture({
                    size: [b, c],
                    format: "rgba8unorm",
                    usage: GPUTextureUsage.TEXTURE_BINDING | GPUTextureUsage.COPY_DST,
                });
            } else {
                const gl = s.gl;
                obj = gl.createTexture();
                gl.bindTexture(gl.TEXTURE_2D, obj);
                gl.texImage2D(
                    gl.TEXTURE_2D,
                    0,
                    gl.RGBA,
                    b,
                    c,
                    0,
                    gl.RGBA,
                    gl.UNSIGNED_BYTE,
                    bytes?.length ? bytes : null,
                );
                gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MIN_FILTER, gl.NEAREST);
                gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MAG_FILTER, gl.NEAREST);
            }
            try {
                const r = register(id, "texture", s, size, placeholder(), () => {
                    if (s.backend) obj.destroy();
                    else s.gl.deleteTexture(obj);
                });
                Object.assign(r, { obj, width: b, height: c });
            } catch (err) {
                if (s.backend) obj.destroy();
                else s.gl.deleteTexture(obj);
                throw err;
            }
            if (s.backend && bytes?.length) {
                try {
                    submit(s, id, () =>
                        s.deviceGPU.queue.writeTexture(
                            { texture: obj },
                            bytes,
                            { bytesPerRow: b * 4 },
                            [b, c],
                        ),
                    );
                } catch (err) {
                    ctx.release(id);
                    throw err;
                }
            }
            return 0;
        }
        if (op === 504) {
            const s = surface(a);
            if (!s.ready) fail();
            integer(b, 0, 1); // nearest or linear, clamp-to-edge
            let obj;
            if (s.backend) {
                const f = b ? "linear" : "nearest";
                obj = s.deviceGPU.createSampler({ magFilter: f, minFilter: f });
            } else {
                const gl = s.gl;
                obj = gl.createSampler();
                gl.samplerParameteri(obj, gl.TEXTURE_MIN_FILTER, b ? gl.LINEAR : gl.NEAREST);
                gl.samplerParameteri(obj, gl.TEXTURE_MAG_FILTER, b ? gl.LINEAR : gl.NEAREST);
                gl.samplerParameteri(obj, gl.TEXTURE_WRAP_S, gl.CLAMP_TO_EDGE);
                gl.samplerParameteri(obj, gl.TEXTURE_WRAP_T, gl.CLAMP_TO_EDGE);
            }
            try {
                const r = register(id, "sampler", s, 0, placeholder(), () => {
                    if (!s.backend) s.gl.deleteSampler(obj);
                });
                r.obj = obj;
            } catch (err) {
                if (!s.backend) s.gl.deleteSampler(obj);
                throw err;
            }
            return 0;
        }
        if (op === 505) {
            const s = surface(a);
            if (!s.ready) fail();
            const desc = shader(text);
            const spec = s.backend ? desc?.webgpu : desc?.webgl;
            if (!spec) invalid();
            integer(b, 0, 3); // bit 0 depth, bit 1 alpha blend
            const r = register(id, "pipeline", s, 0, placeholder(), () => {
                if (!s.backend && r.obj) s.gl.deleteProgram(r.obj);
            });
            Object.assign(r, { spec, flags: b, bindings: new Map() });
            try {
                if (!s.backend) {
                    r.obj = compile(s.gl, spec);
                    r.ready = true;
                } else {
                    if (spec.compute) ctx.need("gpu.compute");
                    task(r, async () => {
                        const dev = s.deviceGPU,
                            module = dev.createShaderModule({ code: spec.code });
                        if (spec.compute) {
                            r.obj = await dev.createComputePipelineAsync({
                                layout: "auto",
                                compute: { module, entryPoint: spec.compute },
                            });
                        } else {
                            const layout = spec.layout || [];
                            const buffers = layout.length
                                ? [
                                      {
                                          arrayStride: integer(spec.stride, 4, 256),
                                          attributes: layout.map((x) => ({
                                              shaderLocation: integer(x.location, 0, 15),
                                              offset: integer(x.offset, 0, 252),
                                              format: [
                                                  "float32",
                                                  "float32x2",
                                                  "float32x3",
                                                  "float32x4",
                                              ][integer(x.components, 1, 4) - 1],
                                          })),
                                      },
                                  ]
                                : [];
                            const target = { format: s.format };
                            if (b & 2)
                                target.blend = {
                                    color: {
                                        srcFactor: "src-alpha",
                                        dstFactor: "one-minus-src-alpha",
                                        operation: "add",
                                    },
                                    alpha: {
                                        srcFactor: "one",
                                        dstFactor: "one-minus-src-alpha",
                                        operation: "add",
                                    },
                                };
                            const opts = {
                                layout: "auto",
                                vertex: { module, entryPoint: spec.vertex, buffers },
                                fragment: { module, entryPoint: spec.fragment, targets: [target] },
                                primitive: { topology: "triangle-list" },
                            };
                            if (b & 1)
                                opts.depthStencil = {
                                    format: "depth24plus",
                                    depthWriteEnabled: true,
                                    depthCompare: "less",
                                };
                            r.obj = await dev.createRenderPipelineAsync(opts);
                        }
                        r.ready = true;
                    });
                }
            } catch (err) {
                ctx.release(id);
                throw err;
            }
            return 0;
        }
        if (op === 506) {
            const p = get(id, "pipeline"),
                r = get(b, null, p.device);
            integer(a, 0, 15);
            const decl = (p.spec.bindings || []).find((x) => x.binding === a);
            if (
                !decl ||
                !(
                    {
                        uniform: "buffer",
                        storage: "buffer",
                        texture: "texture",
                        sampler: "sampler",
                    }[decl.type] === r.type
                )
            )
                invalid();
            if (r.type === "buffer" && r.kind !== (decl.type === "uniform" ? 3 : 4)) invalid();
            p.bindings.set(a, r);
            return 0;
        }
        if (op === 507 || op === 508) {
            const p = get(id, "pipeline"),
                s = p.device;
            if (!p.ready || !s.ready) fail();
            const bindings = p.spec.bindings || [];
            const bound = bindings.map((x) => {
                if (!p.bindings.has(x.binding)) invalid();
                const r = p.bindings.get(x.binding);
                if (!r.alive || r.device !== s) invalid();
                return [x, r];
            });
            if (op === 508) {
                ctx.need("gpu.compute");
                if (!s.backend || !p.spec.compute) invalid();
                integer(a, 1, 256);
                integer(b, 1, 256);
                integer(c, 1, 256);
                if (a * b * c > 4096) limit();
            } else {
                if (p.spec.compute) invalid();
                const vertex = a ? get(a, "buffer", s) : null,
                    index = b ? get(b, "buffer", s) : null;
                if ((vertex && vertex.kind !== 0) || (index && ![1, 2].includes(index.kind)))
                    invalid();
                integer(c, 1, 65536);
                integer(d, 0, 65535);
                integer(e, 1, 256);
                if (c * e > 262144) limit();
                if (index && (d + c) * (index.kind === 1 ? 2 : 4) > index.size) invalid();
                if (!index && vertex && p.spec.stride && (d + c) * p.spec.stride > vertex.size)
                    invalid();
                if ((p.spec.layout || []).length && !vertex) invalid();
            }
            if (s.backend) {
                submit(s, id, () => {
                    const dev = s.deviceGPU,
                        encoder = dev.createCommandEncoder();
                    const entries = bound.map(([decl, r]) => ({
                        binding: decl.binding,
                        resource:
                            r.type === "buffer"
                                ? { buffer: r.obj }
                                : r.type === "texture"
                                  ? r.obj.createView()
                                  : r.obj,
                    }));
                    const bind = entries.length
                        ? dev.createBindGroup({ layout: p.obj.getBindGroupLayout(0), entries })
                        : null;
                    if (op === 508) {
                        const pass = encoder.beginComputePass();
                        pass.setPipeline(p.obj);
                        if (bind) pass.setBindGroup(0, bind);
                        pass.dispatchWorkgroups(a, b, c);
                        pass.end();
                    } else {
                        const opts = {
                            colorAttachments: [
                                {
                                    view: s.gpu.getCurrentTexture().createView(),
                                    loadOp: "load",
                                    storeOp: "store",
                                },
                            ],
                        };
                        if (p.flags & 1)
                            opts.depthStencilAttachment = {
                                view: s.depth.createView(),
                                depthLoadOp: "load",
                                depthStoreOp: "store",
                            };
                        const pass = encoder.beginRenderPass(opts);
                        pass.setPipeline(p.obj);
                        if (bind) pass.setBindGroup(0, bind);
                        if (a) pass.setVertexBuffer(0, get(a, "buffer", s).obj);
                        if (b) {
                            const idx = get(b, "buffer", s);
                            pass.setIndexBuffer(idx.obj, idx.kind === 1 ? "uint16" : "uint32");
                            pass.drawIndexed(c, e, d);
                        } else pass.draw(c, e, d);
                        pass.end();
                    }
                    dev.queue.submit([encoder.finish()]);
                });
            } else {
                const gl = s.gl;
                if (gl.isContextLost()) fail();
                gl.viewport(0, 0, s.width, s.height);
                gl.useProgram(p.obj);
                if (p.flags & 1) {
                    gl.enable(gl.DEPTH_TEST);
                    gl.depthFunc(gl.LESS);
                } else gl.disable(gl.DEPTH_TEST);
                if (p.flags & 2) {
                    gl.enable(gl.BLEND);
                    gl.blendFunc(gl.SRC_ALPHA, gl.ONE_MINUS_SRC_ALPHA);
                } else gl.disable(gl.BLEND);
                for (const [decl, r] of bound) {
                    if (decl.type === "uniform") {
                        const index = gl.getUniformBlockIndex(p.obj, decl.name);
                        if (index === gl.INVALID_INDEX) invalid();
                        gl.uniformBlockBinding(p.obj, index, decl.binding);
                        gl.bindBufferBase(gl.UNIFORM_BUFFER, decl.binding, r.obj);
                    } else if (decl.type === "texture") {
                        const unit = integer(decl.unit ?? decl.binding, 0, 15);
                        gl.activeTexture(gl.TEXTURE0 + unit);
                        gl.bindTexture(gl.TEXTURE_2D, r.obj);
                        gl.uniform1i(gl.getUniformLocation(p.obj, decl.name), unit);
                    } else if (decl.type === "sampler")
                        gl.bindSampler(integer(decl.unit ?? decl.binding, 0, 15), r.obj);
                    else invalid();
                }
                const layout = p.spec.layout || [];
                if (a) gl.bindBuffer(gl.ARRAY_BUFFER, get(a, "buffer", s).obj);
                for (let i = 0; i < 16; i++) gl.disableVertexAttribArray(i);
                for (const x of layout) {
                    gl.enableVertexAttribArray(x.location);
                    gl.vertexAttribPointer(
                        x.location,
                        x.components,
                        gl.FLOAT,
                        false,
                        p.spec.stride,
                        x.offset,
                    );
                }
                if (b) {
                    const idx = get(b, "buffer", s);
                    gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER, idx.obj);
                    gl.drawElementsInstanced(
                        gl.TRIANGLES,
                        c,
                        idx.kind === 1 ? gl.UNSIGNED_SHORT : gl.UNSIGNED_INT,
                        d * (idx.kind === 1 ? 2 : 4),
                        e,
                    );
                } else gl.drawArraysInstanced(gl.TRIANGLES, d, c, e);
                if (gl.getError() !== gl.NO_ERROR) fail();
            }
            return 0;
        }
        if (op === 509) {
            const r = get(id, "buffer"),
                s = r.device;
            integer(a, 0, r.size);
            integer(b, 4, Math.min(r.size - a, 1048576));
            if (a % 4 || b % 4) invalid();
            if (pending >= 8 || (s.backend && submissions >= 4)) limit();
            task(
                r,
                async () => {
                    let data;
                    if (s.backend) {
                        const dev = s.deviceGPU,
                            tmp = dev.createBuffer({
                                size: b,
                                usage: GPUBufferUsage.COPY_DST | GPUBufferUsage.MAP_READ,
                            });
                        try {
                            submit(s, id, () => {
                                const enc = dev.createCommandEncoder();
                                enc.copyBufferToBuffer(r.obj, a, tmp, 0, b);
                                dev.queue.submit([enc.finish()]);
                            });
                            await tmp.mapAsync(GPUMapMode.READ);
                            data = new Uint8Array(tmp.getMappedRange()).slice();
                            tmp.unmap();
                        } finally {
                            tmp.destroy();
                        }
                    } else {
                        data = new Uint8Array(b);
                        const gl = s.gl;
                        gl.bindBuffer(gl.COPY_READ_BUFFER, r.obj);
                        gl.getBufferSubData(gl.COPY_READ_BUFFER, a, data);
                        await Promise.resolve();
                    }
                    if (r.alive) ctx.emit(60, id, 0, "", data);
                },
                false,
                true,
            );
            return 0;
        }
        if (op === 510) {
            get(id);
            ctx.release(id);
            return 0;
        }
        if (op === 514) {
            const r = get(id,"texture"), s = r.device;
            const firstRow = integer(a,0,r.height-1), rows = integer(b,1,r.height-firstRow);
            if (!(bytes instanceof Uint8Array) || bytes.length !== r.width * rows * 4) invalid();
            if (s.backend) submit(s,id,()=>s.deviceGPU.queue.writeTexture(
                {texture:r.obj,origin:{x:0,y:firstRow,z:0}},bytes,{bytesPerRow:r.width*4},[r.width,rows]));
            else {
                s.gl.bindTexture(s.gl.TEXTURE_2D,r.obj);
                s.gl.texSubImage2D(s.gl.TEXTURE_2D,0,0,firstRow,r.width,rows,s.gl.RGBA,s.gl.UNSIGNED_BYTE,bytes);
            }
            return 0;
        }
        if (op === 511) {
            const r = get(id, "texture"),
                s = r.device;
            if (!(bytes instanceof Uint8Array) || bytes.length !== a * b * 4) invalid();
            // Full texture replacement is bounded by the original allocation.
            if (a !== r.width || b !== r.height) invalid();
            if (s.backend)
                submit(s, id, () =>
                    s.deviceGPU.queue.writeTexture(
                        { texture: r.obj },
                        bytes,
                        { bytesPerRow: a * 4 },
                        [a, b],
                    ),
                );
            else {
                const gl = s.gl;
                gl.bindTexture(gl.TEXTURE_2D, r.obj);
                gl.texSubImage2D(gl.TEXTURE_2D, 0, 0, 0, a, b, gl.RGBA, gl.UNSIGNED_BYTE, bytes);
            }
            return 0;
        }
        if (op === 513) {
            const s = surface(id);
            if (!s.ready) fail();
            task(
                s,
                async () => {
                    if (s.backend) await s.deviceGPU.queue.onSubmittedWorkDone();
                    else {
                        const gl = s.gl;
                        const fence = gl.fenceSync(gl.SYNC_GPU_COMMANDS_COMPLETE, 0);
                        if (!fence) fail();
                        gl.flush();
                        try {
                            let done = false;
                            for (let i = 0; i < 500 && s.alive; i++) {
                                const state = gl.clientWaitSync(fence, 0, 0);
                                if (
                                    state === gl.ALREADY_SIGNALED ||
                                    state === gl.CONDITION_SATISFIED
                                ) {
                                    done = true;
                                    break;
                                }
                                if (state === gl.WAIT_FAILED) fail();
                                await new Promise((resolve) => setTimeout(resolve, 10));
                            }
                            if (!done) fail();
                        } finally {
                            gl.deleteSync(fence);
                        }
                    }
                    if (s.alive) ctx.emit(61, id);
                },
                false,
            );
            return 0;
        }
        if (op === 512) {
            const s = surface(id);
            if (!s.ready) fail();
            const color = [
                (a >>> 24) / 255,
                ((a >>> 16) & 255) / 255,
                ((a >>> 8) & 255) / 255,
                (a & 255) / 255,
            ];
            if (s.backend) {
                submit(s, id, () => {
                    const enc = s.deviceGPU.createCommandEncoder();
                    const pass = enc.beginRenderPass({
                        colorAttachments: [
                            {
                                view: s.gpu.getCurrentTexture().createView(),
                                clearValue: color,
                                loadOp: "clear",
                                storeOp: "store",
                            },
                        ],
                        depthStencilAttachment: {
                            view: s.depth.createView(),
                            depthClearValue: 1,
                            depthLoadOp: "clear",
                            depthStoreOp: "store",
                        },
                    });
                    pass.end();
                    s.deviceGPU.queue.submit([enc.finish()]);
                });
            } else {
                const gl = s.gl;
                gl.viewport(0, 0, s.width, s.height);
                gl.clearColor(...color);
                gl.clearDepth(1);
                gl.clear(gl.COLOR_BUFFER_BIT | gl.DEPTH_BUFFER_BIT);
            }
            return 0;
        }
        invalid();
    }
    return { command, close() {} };
}
