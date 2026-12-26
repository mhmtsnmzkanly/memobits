// Trusted page-side service broker. No guest-provided URLs, markup or JavaScript.
const MAX_TEXT = 4096, MAX_COMMANDS = 128, MAX_PENDING = 16;
const encoder = new TextEncoder(), decoder = new TextDecoder("utf-8", {fatal: true, ignoreBOM: true});
const operations = ["button", "label", "canvas", "gl_canvas", "set_text", "set_color",
    "set_background", "set_font_size", "listen", "draw_color", "rect", "gl_clear",
    "gl_triangle", "release", "fetch_start", "store_put", "store_get", "store_delete"];
export function guestCallbacks(state, send) {
    const callbacks = {
        event_kind: () => state.event.kind,
        event_id: () => state.event.id,
        event_status: () => state.event.status,
        event_len: () => state.event.bytes.length,
        event_byte: i => state.event.bytes[i] ?? -1,
        text_reset: () => { state.text = []; state.overflow = false; },
        text_byte: b => {
            if (state.text.length >= MAX_TEXT || b < 0 || b > 255) state.overflow = true;
            else state.text.push(b);
        },
    };
    for (const op of operations) callbacks[op] = (...args) => {
        if (++state.count > MAX_COMMANDS) throw Error("command limit exceeded");
        let text = "";
        try {
            if (state.overflow) throw Error();
            text = decoder.decode(Uint8Array.from(state.text));
        } catch {
            state.text = []; state.overflow = false;
            send({op: "invalid", args: [], text: ""}); return;
        }
        send({op, args, text});
        state.text = []; state.overflow = false;
    };
    return callbacks;
}
export function eventState(event = {kind: 0, id: 0, status: 0, text: ""}) {
    return {event: {...event, bytes: encoder.encode(event.text ?? "")}, text: [], overflow: false, count: 0};
}
const int = (x, min, max) => Number.isInteger(x) && x >= min && x <= max;
const color = s => /^#[0-9a-fA-F]{6}$/.test(s);
export function createBrowserServices(root, {grants = [], endpoints = {}, origins = [], storage = null} = {}, deliver) {
    const allowed = new Set(grants), handles = new Map(), pending = new Map();
    // Snapshot policy so later mutations cannot expand a running guest's grants.
    const routes = new Map(Object.entries(endpoints).map(([id, url]) => [Number(id), String(url)]));
    const baseURL = location.href;
    const permittedOrigins = new Set([location.origin, ...origins]);
    let starts = [];
    const space = storage && typeof storage.namespace === "string" ?
        {namespace: storage.namespace, keys: new Set(Array.isArray(storage.keys) ? storage.keys : [])} : null;
    const arity = {button:2,label:2,canvas:4,gl_canvas:4,set_text:1,set_color:1,
        set_background:1,set_font_size:2,listen:1,draw_color:1,rect:5,gl_clear:2,
        gl_triangle:8,release:1,fetch_start:2,store_put:2,store_get:2,store_delete:2};
    let closed = false, database = null, opening = null;
    const emit = (kind, id, status, text = "") => {
        if (!closed) deliver({kind, id, status, text});
    };
    const need = service => { if (!allowed.has(service)) throw 1; };
    const node = (id, kind) => {
        const h = handles.get(id);
        if (!h || (kind && h.kind !== kind)) throw 2;
        return h;
    };
    const parent = id => id === 0 ? root : node(id, "label").el;
    const finish = (id, status, text = "") => {
        const task = pending.get(id);
        if (!task) return;
        pending.delete(id);
        clearTimeout(task.timer);
        emit(2, id, status, text);
    };
    function begin(id, operation) {
        if (!int(id, 1, 2147483647) || pending.has(id)) throw 2;
        if (pending.size >= MAX_PENDING) throw 4;
        const controller = new AbortController();
        const task = {controller, timer: setTimeout(() => {
            controller.abort(); finish(id, 3);
        }, 10000)};
        pending.set(id, task);
        Promise.resolve().then(() => operation(controller.signal)).then(
            value => { if (pending.get(id) === task) finish(id, 0, value ?? ""); },
            error => { if (pending.get(id) === task) finish(id, error === 5 ? 5 : 3); });
    }
    function openDatabase() {
        if (closed) return Promise.reject(3);
        if (database) return Promise.resolve(database);
        if (!opening) opening = new Promise((resolve, reject) => {
            const request = indexedDB.open("memobits-web-" + space.namespace, 1);
            let rejected = false;
            request.onupgradeneeded = () => request.result.createObjectStore("values");
            request.onerror = () => reject(3);
            request.onblocked = () => { rejected = true; reject(3); };
            request.onsuccess = () => {
                const db = request.result;
                if (closed || rejected) { db.close(); reject(3); return; }
                database = db;
                db.onversionchange = () => { db.close(); database = null; opening = null; };
                resolve(db);
            };
        }).catch(error => { opening = null; throw error; });
        return opening;
    }
    async function store(op, key, value, signal) {
        const db = await openDatabase();
        if (closed || signal.aborted) throw 3;
        return new Promise((resolve, reject) => {
            const tx = db.transaction("values", op === "store_get" ? "readonly" : "readwrite");
            const s = tx.objectStore("values");
            const req = op === "store_get" ? s.get(key) :
                op === "store_put" ? s.put(value, key) : s.delete(key);
            const abort = () => { try { tx.abort(); } catch {} };
            signal.addEventListener("abort", abort, {once: true});
            const clean = () => signal.removeEventListener("abort", abort);
            tx.onabort = tx.onerror = () => { clean(); reject(3); };
            tx.oncomplete = () => {
                clean();
                if (op === "store_get" && req.result === undefined) reject(5);
                else if (op === "store_get" && (typeof req.result !== "string" ||
                    encoder.encode(req.result).length > MAX_TEXT)) reject(3);
                else resolve(op === "store_get" ? req.result : "");
            };
        });
    }
    function release(id) {
        const h = node(id);
        for (const [child, item] of [...handles]) {
            if (item.parent === id) release(child);
        }
        h.abort?.abort();
        if (h.gl) {
            if (h.buffer) h.gl.deleteBuffer(h.buffer);
            if (h.program) h.gl.deleteProgram(h.program);
            h.gl.getExtension("WEBGL_lose_context")?.loseContext();
        }
        h.el.remove();
        handles.delete(id);
    }
    function command({op, args = [], text = ""}) {
        if (closed) return;
        const [a,b,c,d,e] = args;
        try {
            if (!Object.hasOwn(arity, op) || !Array.isArray(args) || args.length !== arity[op] ||
                !args.every(x => int(x, -2147483648, 2147483647)) || typeof text !== "string" ||
                encoder.encode(text).length > MAX_TEXT) throw 2;
            if (["button","label","canvas","gl_canvas"].includes(op)) {
                need(op === "canvas" ? "canvas" : op === "gl_canvas" ? "webgl" : "dom");
                if (!int(a, 1, 64) || handles.has(a)) throw 2;
                const p = parent(b);
                const el = document.createElement(op === "button" ? "button" :
                    op === "label" ? "div" : "canvas");
                const h = {el, kind: op, parent: b};
                if (op === "button") el.type = "button";
                if (op.endsWith("canvas")) {
                    if (!int(c,1,1024) || !int(d,1,1024)) throw 2;
                    el.width = c; el.height = d;
                    el.setAttribute("aria-label", op === "canvas" ? "Canvas 2D drawing" : "WebGL drawing");
                    if (op === "canvas") {
                        h.ctx = el.getContext("2d");
                        if (!h.ctx) throw 3;
                    } else {
                        h.gl = el.getContext("webgl", {preserveDrawingBuffer: true});
                        if (!h.gl) throw 3;
                    }
                }
                p.appendChild(el); handles.set(a, h); return;
            }
            if (["set_text","set_color","set_background","set_font_size","listen"].includes(op)) {
                need("dom");
                const h = node(a);
                if (!["button","label"].includes(h.kind)) throw 2;
                if (op === "set_text") {
                    if ([...handles.values()].some(x => x.parent === a)) throw 2;
                    h.el.textContent = text;
                } else if (op === "listen") {
                    if (h.kind !== "button" || h.abort) throw 2;
                    h.abort = new AbortController();
                    h.el.addEventListener("click", () => emit(1, a, 0), {signal: h.abort.signal});
                } else if (op === "set_font_size") {
                    if (!int(b, 8, 96)) throw 2;
                    h.el.style.fontSize = b + "px";
                } else {
                    if (!color(text)) throw 2;
                    h.el.style[op === "set_color" ? "color" : "backgroundColor"] = text;
                }
                return;
            }
            if (op === "draw_color" || op === "rect") {
                need("canvas"); const {ctx} = node(a, "canvas");
                if (op === "draw_color") {
                    if (!color(text)) throw 2;
                    ctx.fillStyle = text;
                } else {
                    if (![b,c,d,e].every(x => int(x, 0, 1024))) throw 2;
                    ctx.fillRect(b,c,d,e);
                }
                return;
            }
            if (op === "gl_clear") {
                need("webgl"); const {gl} = node(a, "gl_canvas");
                const palette = [[0,0,0],[1,0,0],[0,1,0],[0,0,1],[1,1,1]];
                if (!int(b,0,4)) throw 2;
                gl.clearColor(...palette[b], 1); gl.clear(gl.COLOR_BUFFER_BIT); return;
            }
            if (op === "gl_triangle") {
                need("webgl");
                const h = node(a, "gl_canvas"), gl = h.gl;
                const [id, x1, y1, x2, y2, x3, y3, shade] = args;
                if (![x1,x2,x3].every(x => int(x,0,h.el.width)) ||
                    ![y1,y2,y3].every(y => int(y,0,h.el.height)) || !int(shade,0,4)) throw 2;
                if (!h.program) {
                    let vs, fs, program, buffer;
                    try {
                        const shader = (type, source) => {
                            const s = gl.createShader(type);
                            if (!s) throw 3;
                            gl.shaderSource(s, source); gl.compileShader(s);
                            if (!gl.getShaderParameter(s, gl.COMPILE_STATUS)) { gl.deleteShader(s); throw 3; }
                            return s;
                        };
                        vs = shader(gl.VERTEX_SHADER, "attribute vec2 p; void main(){gl_Position=vec4(p,0.0,1.0);}");
                        fs = shader(gl.FRAGMENT_SHADER, "precision mediump float; uniform vec3 c; void main(){gl_FragColor=vec4(c,1.0);}");
                        program = gl.createProgram();
                        if (!program) throw 3;
                        gl.attachShader(program,vs); gl.attachShader(program,fs); gl.linkProgram(program);
                        if (!gl.getProgramParameter(program, gl.LINK_STATUS)) throw 3;
                        buffer = gl.createBuffer();
                        if (!buffer) throw 3;
                        h.program = program; h.buffer = buffer;
                    } catch (error) {
                        if (buffer) gl.deleteBuffer(buffer);
                        if (program) gl.deleteProgram(program);
                        throw error;
                    } finally {
                        if (vs) gl.deleteShader(vs);
                        if (fs) gl.deleteShader(fs);
                    }
                }
                const palette = [[0,0,0],[1,0,0],[0,1,0],[0,0,1],[1,1,1]];
                const x = n => n / h.el.width * 2 - 1, y = n => 1 - n / h.el.height * 2;
                gl.useProgram(h.program);
                gl.bindBuffer(gl.ARRAY_BUFFER,h.buffer);
                gl.bufferData(gl.ARRAY_BUFFER,new Float32Array([x(x1),y(y1),x(x2),y(y2),x(x3),y(y3)]),gl.STREAM_DRAW);
                const p = gl.getAttribLocation(h.program,"p");
                gl.enableVertexAttribArray(p); gl.vertexAttribPointer(p,2,gl.FLOAT,false,0,0);
                gl.uniform3fv(gl.getUniformLocation(h.program,"c"),palette[shade]);
                gl.drawArrays(gl.TRIANGLES,0,3);
                gl.disableVertexAttribArray(p);
                if (gl.getError() !== gl.NO_ERROR) throw 3;
                return;
            }
            if (op === "release") { release(a); return; }
            if (op === "fetch_start") {
                need("network");
                if (!routes.has(b)) throw 1;
                const url = new URL(routes.get(b), baseURL);
                const loopback = ["localhost", "127.0.0.1", "[::1]"].includes(url.hostname);
                if (!(url.protocol === "https:" || (url.protocol === "http:" && loopback)) ||
                    !permittedOrigins.has(url.origin) || url.username || url.password) throw 1;
                const now = performance.now();
                starts = starts.filter(t => now - t < 10000);
                if (starts.length >= 32) throw 4;
                starts.push(now);
                begin(a, async signal => {
                    const response = await fetch(url, {signal, credentials: "omit", redirect: "error",
                        mode: "cors", referrerPolicy: "no-referrer"});
                    if (!response.ok) { await response.body?.cancel(); throw 3; }
                    const reader = response.body?.getReader();
                    if (!reader) return "";
                    const chunks = []; let n = 0;
                    try {
                        for (;;) {
                            const {done, value} = await reader.read();
                            if (done) break;
                            n += value.length;
                            if (n > MAX_TEXT) { await reader.cancel(); throw 3; }
                            chunks.push(value);
                        }
                    } finally { reader.releaseLock(); }
                    const bytes = new Uint8Array(n); let offset = 0;
                    for (const chunk of chunks) { bytes.set(chunk, offset); offset += chunk.length; }
                    return decoder.decode(bytes);
                }); return;
            }
            if (op.startsWith("store_")) {
                need("storage");
                if (!space || !/^[a-z0-9_-]{1,64}$/.test(space.namespace) ||
                    !space.keys.has(b) || !int(b,1,64)) throw 1;
                begin(a, signal => store(op, b, text, signal)); return;
            }
        } catch (error) {
            emit(3, a ?? 0, [1,2,3,4,5].includes(error) ? error : 3);
        }
    }
    return {command, close() {
        if (closed) return;
        closed = true;
        for (const task of pending.values()) { clearTimeout(task.timer); task.controller.abort(); }
        pending.clear();
        for (const id of [...handles.keys()]) if (handles.has(id)) release(id);
        database?.close(); database = null;
    }, stats: () => ({handles: handles.size, pending: pending.size, closed})};
}
