import { ensureResponseOk } from "./http-response.mjs";
// Optional browser capabilities. All authority is supplied by the page policy.
export function install(ctx) {
    const policy = ctx.policy.advanced ?? {};
    const tasks = new Map(), inflight = new Set(), devices = new Map(), screens = new Map(), html = new Set(), svg = new Set();
    let starts = [];
    let closed = false, pushBusy = false;
    const enc = new TextEncoder();
    function run(id, fn) {
        if (id <= 0 || tasks.has(id)) throw 2;
        if (inflight.size >= 16) throw 4;
        const ac = new AbortController();
        tasks.set(id, ac);
        inflight.add(ac);
        const timer = setTimeout(() => {
            ac.abort();
            if (tasks.get(id) === ac) tasks.delete(id);
            if (!closed) ctx.emit(2,id,3);
        }, 10000);
        ac.timer = timer;
        Promise.resolve().then(() => {
            if (closed || ac.signal.aborted) throw 3;
            return fn(ac.signal);
        }).then(value => {
            if (!closed && !ac.signal.aborted) {
                if (value instanceof Uint8Array) ctx.emit(2,id,0,"",value);
                else ctx.emit(2, id, 0, value ?? "");
            }
        }, error => {
            if (!closed && !ac.signal.aborted) ctx.emit(2, id, [1,2,4,5].includes(error) ? error : 3);
        }).finally(() => {
            clearTimeout(timer);
            inflight.delete(ac);
            if (tasks.get(id) === ac) tasks.delete(id);
        });
    }
    function key(k) {
        const name = policy.files?.[String(k)];
        if (typeof name !== "string" || !/^[a-zA-Z0-9_-]{1,64}$/.test(name)) throw 1;
        return name;
    }
    function namespace() {
        if (typeof policy.namespace !== "string" || !/^[a-zA-Z0-9_-]{1,64}$/.test(policy.namespace)) throw 1;
        return "memobits-" + policy.namespace;
    }
    async function disposeDevice(kind, resource, reader) {
        if (reader) {
            try { await reader.cancel(); } catch {}
            try { reader.releaseLock(); } catch {}
        }
        if (!resource) return;
        try {
            if (kind === "bluetooth") resource.gatt?.disconnect();
            else await resource.close();
        } catch {}
    }
    function command(op, args, text) {
        const [id, a, b] = args;
        if (op === 600) {
            ctx.need("advanced.network");
            const now = Date.now();
            starts = starts.filter(t=>now-t < 10000);
            if (starts.length >= 32) throw 4;
            const route = policy.routes?.[String(a)];
            if (!route || !["GET","POST"].includes(route.method)) throw 1;
            let url;
            try { url = new URL(route.url, location.href); } catch { throw 2; }
            if (url.username || url.password || url.hash ||
                !(url.protocol === "https:" || (url.protocol === "http:" && url.hostname === "127.0.0.1")) ||
                !(policy.origins ?? [location.origin]).includes(url.origin)) throw 1;
            if (!Array.isArray(route.items) || !route.items.includes(b)) throw 1;
            if (b < 0 || b > 65535 || enc.encode(text).length > 4096 || (route.method === "GET" && text)) throw 2;
            // The numeric selector is encoded as a query parameter on the approved URL.
            url.searchParams.set("item", String(b));
            const headers = new Headers();
            for (const [k,v] of Object.entries(route.headers ?? {})) {
                if (!["content-type","accept"].includes(k.toLowerCase()) || typeof v !== "string") throw 1;
                headers.set(k,v);
            }
            const credentials = route.cookies === true && url.origin === location.origin ? "same-origin" : "omit";
            starts.push(now);
            run(id, async signal => {
                if (route.auth === true) {
                    if (typeof ctx.hostServices.credentials !== "function") throw 1;
                    const authorization = await ctx.hostServices.credentials(a, signal);
                    if (typeof authorization !== "string" || authorization.length > 4096) throw 1;
                    headers.set("Authorization", authorization);
                }
                const r = await fetch(url, {method:route.method, headers, credentials, redirect:"error",
                    referrerPolicy:"no-referrer", signal, body:route.method === "POST" ? text : undefined});
                await ensureResponseOk(r);
                const reader = r.body?.getReader();
                if (!reader) return "";
                const chunks = []; let size = 0;
                try {
                    for (;;) {
                        const {done,value} = await reader.read();
                        if (done) break;
                        size += value.length;
                        if (size > 4096) throw 4;
                        chunks.push(value);
                    }
                } finally { await reader.cancel().catch(() => {}); }
                const bytes = new Uint8Array(size); let pos = 0;
                for (const chunk of chunks) { bytes.set(chunk,pos); pos += chunk.length; }
                return new TextDecoder("utf-8",{fatal:true}).decode(bytes);
            });
        } else if ([610,611,612].includes(op)) {
            ctx.need("advanced.files");
            const name = key(a), dir = namespace();
            if (enc.encode(text).length > 4096) throw 4;
            run(id, async signal => {
                const root = await navigator.storage.getDirectory();
                const folder = await root.getDirectoryHandle(dir,{create:true});
                if (signal.aborted) throw 3;
                if (op === 612) { await folder.removeEntry(name); return ""; }
                const file = await folder.getFileHandle(name,{create:op === 611});
                if (op === 610) {
                    const blob = await file.getFile();
                    if (blob.size > 4096) throw 4;
                    return new TextDecoder("utf-8", { fatal: true, ignoreBOM: true }).decode(await blob.arrayBuffer());
                }
                const writer = await file.createWritable();
                try {
                    if (signal.aborted) throw 3;
                    await writer.write(text);
                    if (signal.aborted) throw 3;
                    await writer.close();
                } catch (e) { await writer.abort().catch(() => {}); throw e; }
                return "";
            });
        } else if (op === 620) {
            ctx.need("advanced.location");
            run(id, signal => new Promise((resolve,reject) => {
                if (!navigator.geolocation) { reject(3); return; }
                const watch = navigator.geolocation.watchPosition(p => {
                    navigator.geolocation.clearWatch(watch);
                    resolve(JSON.stringify({latitude:p.coords.latitude,longitude:p.coords.longitude,accuracy:p.coords.accuracy}));
                }, () => { navigator.geolocation.clearWatch(watch); reject(1); }, {timeout:9000,maximumAge:0});
                signal.addEventListener("abort", () => { navigator.geolocation.clearWatch(watch); reject(3); }, {once:true});
            }));
        } else if (op === 621) {
            ctx.need("advanced.gamepad");
            if (a < 0 || a > 15) throw 2;
            run(id, async () => {
                const pad = navigator.getGamepads?.()[a];
                if (!pad) throw 5;
                return JSON.stringify({axes:pad.axes.slice(0,16),buttons:pad.buttons.slice(0,32).map(x=>x.value)});
            });
        } else if (op === 646) {
            if (!html.has(id) && !svg.has(id)) throw 2;
            ctx.release(id);
        } else if (op === 643) {
            ctx.need("advanced.html");
            const [,parent,tag] = args;
            const tags = ["section","article","header","footer","h1","h2","p","nav","main","aside","details","summary"];
            if (tag < 0 || tag >= tags.length) throw 2;
            const el = document.createElement(tags[tag]);
            if (text) el.textContent = text;
            ctx.add(id,parent,tag <= 3 || tag >= 7 ? "box" : "text",el);
            html.add(id);
            ctx.onRelease(ctx.node(id),()=>html.delete(id));
        } else if (op === 644) {
            ctx.need("advanced.html");
            if (!html.has(id)) throw 2;
            const el = ctx.node(id).el;
            if (el.childElementCount || !["SECTION","ARTICLE","HEADER","FOOTER","H1","H2","P","NAV","MAIN","ASIDE","SUMMARY"].includes(el.tagName)) throw 2;
            el.textContent = text;
        } else if (op === 645) {
            ctx.need("advanced.css");
            if (!html.has(id)) throw 2;
            const el = ctx.node(id).el;
            const props = [
                ["textAlign",["start","center","end"]],
                ["overflow",["visible","hidden","auto","scroll"]],
                ["position",["static","relative","sticky"]],
                ["alignSelf",["start","center","end","stretch"]],
                ["fontWeight",["normal","bold"]],
                ["whiteSpace",["normal","pre","pre-wrap"]],
                ["boxSizing",["border-box","content-box"]],
            ];
            const spec = props[a];
            if (!spec || !spec[1][b]) throw 2;
            el.style[spec[0]] = spec[1][b];
        } else if (op === 640) {
            ctx.need("advanced.svg");
            const [, parent, width, height] = args;
            if (width < 1 || height < 1 || width > 2048 || height > 2048) throw 2;
            const el = document.createElementNS("http://www.w3.org/2000/svg","svg");
            el.setAttribute("viewBox", `0 0 ${width} ${height}`);
            el.setAttribute("width", String(width)); el.setAttribute("height", String(height));
            el.setAttribute("role","img");
            ctx.add(id,parent,"svg",el);
            svg.add(id);
            ctx.onRelease(ctx.node(id),()=>svg.delete(id));
        } else if (op === 641) {
            ctx.need("advanced.svg");
            const [,parent,x,y,width,height] = args;
            if (!/^#[0-9a-fA-F]{6}$/.test(text)) throw 2;
            if (!svg.has(parent)) throw 2;
            const owner = ctx.node(parent,"svg");
            if (![x,y,width,height].every(n=>n>=0 && n<=2048)) throw 2;
            // Shapes are owned by the SVG node and removed with its parent.
            const rect = document.createElementNS("http://www.w3.org/2000/svg","rect");
            for (const [k,v] of Object.entries({x,y,width,height,fill:text}))
                rect.setAttribute(k,String(v));
            if (owner.el.childElementCount >= 256) throw 4;
            owner.el.append(rect);
        } else if (op === 642) {
            ctx.need("advanced.svg");
            if (enc.encode(text).length > 256) throw 4;
            if (!svg.has(id)) throw 2;
            ctx.node(id,"svg").el.setAttribute("aria-label",text);
        } else if (op === 650) {
            ctx.need("advanced.devices");
            const spec = policy.devices?.[String(a)];
            if (!spec || !["serial","usb","bluetooth"].includes(spec.kind)) throw 1;
            if (devices.has(b) || b <= 0 || devices.size >= 4) throw 2;
            const reservation = {kind:spec.kind, opening:true};
            devices.set(b,reservation);
            try { run(id, async signal => {
                let resource;
                try {
                    if (spec.kind === "serial") {
                        if (!navigator.serial || !Array.isArray(spec.filters) ||
                            !spec.filters.length || !Number.isInteger(spec.baudRate) ||
                            spec.baudRate < 1200 || spec.baudRate > 115200) throw 1;
                        resource = await navigator.serial.requestPort({filters:spec.filters});
                        if (closed || signal.aborted || devices.get(b) !== reservation) throw 3;
                        await resource.open({baudRate:spec.baudRate});
                    } else if (spec.kind === "usb") {
                        if (!navigator.usb || !Array.isArray(spec.filters) || !spec.filters.length) throw 1;
                        resource = await navigator.usb.requestDevice({filters:spec.filters});
                        if (closed || signal.aborted || devices.get(b) !== reservation) throw 3;
                        await resource.open();
                    } else {
                        if (!navigator.bluetooth || typeof spec.service !== "string") throw 1;
                        resource = await navigator.bluetooth.requestDevice({filters:[{services:[spec.service]}]});
                        if (closed || signal.aborted || devices.get(b) !== reservation) throw 3;
                        await resource.gatt.connect();
                    }
                    if (closed || signal.aborted || devices.get(b) !== reservation) throw 3;
                    devices.set(b,{kind:spec.kind,resource,spec});
                    return "";
                } catch (error) {
                    if (devices.get(b) === reservation) devices.delete(b);
                    await disposeDevice(spec.kind,resource);
                    throw error;
                }
            }); } catch (error) { devices.delete(b); throw error; }
        } else if (op === 651) {
            ctx.need("advanced.devices");
            const dev = devices.get(a);
            if (!dev || dev.opening) throw 2;
            run(id, async () => {
                devices.delete(a);
                await disposeDevice(dev.kind,dev.resource,dev.reader);
                return "";
            });
        } else if (op === 652) {
            ctx.need("advanced.devices");
            const dev = devices.get(a);
            if (!dev || dev.opening || dev.kind !== "bluetooth" || typeof dev.spec.characteristic !== "string") throw 2;
            run(id, async signal => {
                const service = await dev.resource.gatt.getPrimaryService(dev.spec.service);
                if (signal.aborted || devices.get(a) !== dev) throw 3;
                const characteristic = await service.getCharacteristic(dev.spec.characteristic);
                if (signal.aborted || devices.get(a) !== dev) throw 3;
                const value = await characteristic.readValue();
                if (signal.aborted || devices.get(a) !== dev) throw 3;
                if (value.byteLength > 512) throw 4;
                return Array.from(new Uint8Array(value.buffer,value.byteOffset,value.byteLength),
                    x=>x.toString(16).padStart(2,"0")).join("");
            });
        } else if (op === 653) {
            ctx.need("advanced.devices");
            const dev = devices.get(a);
            if (!dev || dev.opening || !["serial","usb"].includes(dev.kind) || b < 1 || b > 512) throw 2;
            run(id, async signal => {
                let bytes;
                if (dev.kind === "serial") {
                    if (!dev.resource.readable || dev.resource.readable.locked) throw 2;
                    const reader = dev.resource.readable.getReader();
                    dev.reader = reader;
                    const abort = () => void reader.cancel().catch(() => {});
                    signal.addEventListener("abort",abort,{once:true});
                    try {
                        const {value,done} = await reader.read();
                        if (done || !value || value.length > b) throw 4;
                        bytes = value;
                    } finally {
                        signal.removeEventListener("abort",abort);
                        dev.reader = undefined;
                        reader.releaseLock();
                    }
                } else {
                    const {interfaceNumber,endpointNumber} = dev.spec;
                    if (!Number.isInteger(interfaceNumber) || interfaceNumber < 0 || interfaceNumber > 255 ||
                        !Number.isInteger(endpointNumber) || endpointNumber < 1 || endpointNumber > 15) throw 1;
                    const abort = () => {
                        if (devices.get(a) === dev) {
                            devices.delete(a);
                            void disposeDevice(dev.kind,dev.resource);
                        }
                    };
                    signal.addEventListener("abort",abort,{once:true});
                    let result;
                    try {
                        if (!dev.resource.configuration)
                            await dev.resource.selectConfiguration(dev.spec.configurationValue ?? 1);
                        if (signal.aborted || devices.get(a) !== dev) throw 3;
                        await dev.resource.claimInterface(interfaceNumber);
                        if (signal.aborted || devices.get(a) !== dev) throw 3;
                        result = await dev.resource.transferIn(endpointNumber,b);
                    } finally {
                        signal.removeEventListener("abort",abort);
                    }
                    if (result.status !== "ok" || !result.data) throw 3;
                    if (result.data.byteLength > b) throw 4;
                    bytes = new Uint8Array(result.data.buffer,result.data.byteOffset,result.data.byteLength);
                }
                if (signal.aborted || devices.get(a) !== dev) throw 3;
                return Array.from(bytes,x=>x.toString(16).padStart(2,"0")).join("");
            });
        } else if (op === 660 || op === 661) {
            ctx.need("advanced.webauthn");
            if (typeof ctx.hostServices.publicKey !== "function") throw 1;
            run(id, async signal => {
                // The trusted application supplies fresh challenge and RP options.
                const publicKey = await ctx.hostServices.publicKey(a, signal, op === 661 ? "create" : "get");
                if (signal.aborted) throw 3;
                const credential = op === 661 ? await navigator.credentials.create({publicKey,signal}) :
                    await navigator.credentials.get({publicKey,signal});
                if (!credential || credential.type !== "public-key") throw 3;
                const b64 = value => {
                    const bytes = new Uint8Array(value);
                    if (bytes.length > 2048) throw 4;
                    return btoa(Array.from(bytes,x=>String.fromCharCode(x)).join(""))
                        .replaceAll("+","-").replaceAll("/","_").replace(/=+$/,"");
                };
                const response = credential.response;
                const proof = op === 661 ? {attestationObject:b64(response.attestationObject),
                    clientDataJSON:b64(response.clientDataJSON)} :
                    {authenticatorData:b64(response.authenticatorData),clientDataJSON:b64(response.clientDataJSON),
                    signature:b64(response.signature),userHandle:response.userHandle ? b64(response.userHandle) : null};
                const result = JSON.stringify({id:credential.id,rawId:b64(credential.rawId),...proof});
                if (enc.encode(result).length > 4096) throw 4;
                return result;
            });
        } else if (op === 670) {
            ctx.need("advanced.codecs");
            const canvas = ctx.node(a,"canvas2d").el;
            if (canvas.width * canvas.height > 65536) throw 4;
            run(id, async signal => {
                if (!globalThis.VideoEncoder || !globalThis.VideoFrame) throw 1;
                const chunks = []; let size = 0, failure;
                const encoder = new VideoEncoder({
                    output(chunk) {
                        size += chunk.byteLength;
                        if (size > 2048) { failure = 4; return; }
                        const bytes = new Uint8Array(chunk.byteLength);
                        chunk.copyTo(bytes); chunks.push(bytes);
                    },
                    error(error) { failure = error; }
                });
                const frame = new VideoFrame(canvas,{timestamp:0});
                const abort = () => { if (encoder.state !== "closed") encoder.close(); };
                signal.addEventListener("abort",abort,{once:true});
                try {
                    encoder.configure({codec:"vp8",width:canvas.width,height:canvas.height,bitrate:100000});
                    encoder.encode(frame,{keyFrame:true});
                    await encoder.flush();
                    if (signal.aborted) throw 3;
                    if (failure) throw failure;
                    const bytes = new Uint8Array(size); let pos = 0;
                    for (const c of chunks) { bytes.set(c,pos); pos += c.length; }
                    return bytes;
                } finally {
                    signal.removeEventListener("abort",abort);
                    frame.close(); if (encoder.state !== "closed") encoder.close();
                }
            });
        } else if (op === 671) {
            ctx.need("advanced.screen");
            if (a <= 0 || screens.has(a) || screens.size >= 2) throw 2;
            const reservation = {opening:true};
            screens.set(a,reservation);
            try { run(id, async signal => {
                let stream, video;
                try {
                    if (!navigator.mediaDevices?.getDisplayMedia) throw 1;
                    stream = await navigator.mediaDevices.getDisplayMedia({video:true,audio:false});
                    if (signal.aborted || closed || screens.get(a) !== reservation) throw 3;
                    video = document.createElement("video");
                    video.muted = true; video.srcObject = stream;
                    const abort = () => {
                        stream.getTracks().forEach(t=>t.stop());
                        video.srcObject = null;
                    };
                    signal.addEventListener("abort",abort,{once:true});
                    try { await video.play(); }
                    finally { signal.removeEventListener("abort",abort); }
                    if (signal.aborted || closed || screens.get(a) !== reservation) throw 3;
                    screens.set(a,{stream,video});
                    return "";
                } catch (error) {
                    stream?.getTracks().forEach(t=>t.stop());
                    if (video) video.srcObject = null;
                    if (screens.get(a) === reservation) screens.delete(a);
                    throw error;
                }
            }); } catch (error) { screens.delete(a); throw error; }
        } else if (op === 672) {
            ctx.need("advanced.screen");
            const screen = screens.get(id), canvas = ctx.node(a,"canvas2d").el;
            if (!screen?.video || !canvas.getContext("2d")) throw 2;
            canvas.getContext("2d").drawImage(screen.video,0,0,canvas.width,canvas.height);
        } else if (op === 673) {
            ctx.need("advanced.screen");
            const screen = screens.get(id);
            if (!screen?.stream) throw 2;
            screen.stream.getTracks().forEach(t=>t.stop());
            screen.video.srcObject = null; screens.delete(id);
        } else if (op === 674) {
            ctx.need("advanced.rtc");
            if (enc.encode(text).length > 1024) throw 4;
            run(id, async signal => {
                if (!globalThis.RTCPeerConnection) throw 1;
                // Local loopback only. No STUN or TURN servers are configured.
                const left = new RTCPeerConnection({iceServers:[]});
                const right = new RTCPeerConnection({iceServers:[]});
                const abort = () => { left.close(); right.close(); };
                signal.addEventListener("abort",abort,{once:true});
                try {
                    const channel = left.createDataChannel("memobits");
                    const reply = new Promise((resolve,reject) => {
                        right.ondatachannel = ({channel:peer}) => {
                            peer.onmessage = e => peer.send(e.data);
                        };
                        channel.onopen = () => channel.send(text);
                        channel.onmessage = e => resolve(String(e.data));
                        channel.onerror = reject;
                        signal.addEventListener("abort",()=>reject(3),{once:true});
                    });
                    await left.setLocalDescription(await left.createOffer());
                    // Wait for complete local candidates before exchanging SDP.
                    reply.catch(()=>{});
                    const gather = pc => pc.iceGatheringState === "complete" ? Promise.resolve() :
                        new Promise((resolve,reject)=>{
                            const clean = () => {
                                pc.removeEventListener("icegatheringstatechange",changed);
                                signal.removeEventListener("abort",cancel);
                            };
                            const changed = () => {
                                if (pc.iceGatheringState === "complete") { clean(); resolve(); }
                            };
                            const cancel = () => { clean(); reject(3); };
                            pc.addEventListener("icegatheringstatechange",changed);
                            signal.addEventListener("abort",cancel,{once:true});
                            if (signal.aborted) cancel();
                        });
                    await gather(left);
                    if (signal.aborted) throw 3;
                    await right.setRemoteDescription(left.localDescription);
                    await right.setLocalDescription(await right.createAnswer());
                    await gather(right);
                    if (signal.aborted) throw 3;
                    await left.setRemoteDescription(right.localDescription);
                    return await reply;
                } finally { signal.removeEventListener("abort",abort); abort(); }
            });
        } else if (op === 675) {
            ctx.need("advanced.rtc");
            if (typeof ctx.hostServices.signal !== "function") throw 1;
            if (enc.encode(text).length > 1024) throw 4;
            const route = policy.rtc?.[String(a)];
            if (!route) throw 1;
            const iceServers = structuredClone(route.iceServers ?? []);
            if (!Array.isArray(iceServers) || iceServers.length > 4 ||
                iceServers.some(s => !Array.isArray(s.urls) || s.urls.some(u =>
                    typeof u !== "string" || !/^stuns?:[a-zA-Z0-9.-]+(?::[0-9]{1,5})?$/.test(u))))
                throw 1;
            run(id, async signal => {
                const pc = new RTCPeerConnection({iceServers});
                const abort = () => pc.close();
                signal.addEventListener("abort",abort,{once:true});
                try {
                    const channel = pc.createDataChannel("memobits");
                    const reply = new Promise((resolve,reject) => {
                        channel.onopen = () => channel.send(text);
                        channel.onmessage = e => {
                            if (typeof e.data !== "string" || enc.encode(e.data).length > 1024) reject(4);
                            else resolve(e.data);
                        };
                        channel.onerror = reject;
                        signal.addEventListener("abort",()=>reject(3),{once:true});
                    });
                    // Attach rejection handling before signalling completes.
                    reply.catch(()=>{});
                    await pc.setLocalDescription(await pc.createOffer());
                    if (pc.iceGatheringState !== "complete") await new Promise((resolve,reject)=>{
                        pc.addEventListener("icegatheringstatechange",()=>{
                            if (pc.iceGatheringState === "complete") resolve();
                        });
                        signal.addEventListener("abort",()=>reject(3),{once:true});
                    });
                    const answer = await ctx.hostServices.signal(a,pc.localDescription.toJSON(),signal);
                    if (!answer || answer.type !== "answer" || typeof answer.sdp !== "string" ||
                        answer.sdp.length > 65536) throw 2;
                    await pc.setRemoteDescription(answer);
                    return await reply;
                } finally { signal.removeEventListener("abort",abort); pc.close(); }
            });
        } else if ([693,694,695].includes(op)) {
            ctx.need("advanced.push");
            const push = ctx.policy.push;
            if (ctx.policy.pwa !== true || !push || String(a) !== String(push.id) ||
                (op !== 695 && typeof ctx.hostServices.push !== "function")) throw 1;
            if (op !== 695 && pushBusy) throw 4;
            run(id, async signal => {
                try {
                    return await subscriptionAction(signal);
                } finally {
                    if (op !== 695) pushBusy = false;
                }
            });
            if (op !== 695) pushBusy = true;
            async function subscriptionAction(signal) {
                const appScope = new URL("./",location.href).href;
                const registration = await navigator.serviceWorker?.getRegistration(appScope);
                if (registration?.scope !== appScope || !registration.pushManager || signal.aborted) throw 1;
                if (op === 695) {
                    const scope = registration.scope;
                    const cache = await caches.open("memobits-v2:"+encodeURIComponent(scope)+":push");
                    const response = await cache.match(new URL("push-latest",scope));
                    if (!response) throw 5;
                    const value = await response.text();
                    if (enc.encode(value).length > 4096) throw 4;
                    return value;
                }
                const existing = await registration.pushManager.getSubscription();
                if (signal.aborted) throw 3;
                if (op === 694) {
                    if (existing) {
                        await ctx.hostServices.push(a,{action:"unsubscribe",subscription:existing.toJSON()},signal);
                        await existing.unsubscribe();
                    }
                    return "";
                }
                if (typeof push.key !== "string" || !/^[A-Za-z0-9_-]{80,100}$/.test(push.key)) throw 2;
                const key = Uint8Array.from(atob(push.key.replace(/-/g,"+").replace(/_/g,"/")),
                    c=>c.charCodeAt(0));
                if (existing) {
                    const current = new Uint8Array(existing.options?.applicationServerKey ?? []);
                    if (current.length !== key.length || current.some((v,i) => v !== key[i])) throw 1;
                }
                const subscription = existing ?? await registration.pushManager.subscribe({
                    userVisibleOnly:true, applicationServerKey:key});
                try {
                    if (signal.aborted) throw 3;
                    await ctx.hostServices.push(a,{action:"subscribe",subscription:subscription.toJSON()},signal);
                    if (signal.aborted) throw 3;
                } catch (error) {
                    if (!existing) await subscription.unsubscribe().catch(()=>{});
                    throw error;
                }
                return "";
            }
        } else if ([690,691,692].includes(op)) {
            ctx.need("advanced.background");
            if (!ctx.policy.pwa || !Object.hasOwn(ctx.policy.background ?? {},String(a))) throw 1;
            run(id, async signal => {
                if (!("serviceWorker" in navigator) || !("caches" in globalThis)) throw 1;
                const scope = new URL("./",location.href);
                const key = new URL("background-"+a,scope);
                const cacheName = "memobits-v2:"+encodeURIComponent(scope.href)+":background";
                if (op === 690) {
                    const registration = await navigator.serviceWorker.getRegistration(scope.href);
                    if (registration?.scope !== scope.href || !registration.sync || signal.aborted) throw 1;
                    await registration.sync.register("memobits-refresh-"+a);
                    return "";
                }
                const cache = await caches.open(cacheName);
                if (op === 692) { await cache.delete(key); return ""; }
                const response = await cache.match(key);
                if (!response) throw 5;
                const text = await response.text();
                if (enc.encode(text).length > 4096) throw 4;
                return text;
            });
        } else if (op === 680) {
            ctx.need("advanced.jobs");
            if (typeof ctx.hostServices.runJob !== "function") throw 1;
            run(id, signal => ctx.hostServices.runJob(a,text,signal));
        } else if (op === 630) {
            ctx.need("advanced.persistence");
            run(id, async () => await navigator.storage.persist() ? "granted" : "denied");
        } else throw 2;
    }
    return {command, close() { closed = true; for (const ac of tasks.values()) { clearTimeout(ac.timer); ac.abort(); } tasks.clear(); for (const dev of devices.values()) void disposeDevice(dev.kind,dev.resource,dev.reader); devices.clear(); for (const {stream,video} of screens.values()) { stream?.getTracks().forEach(t=>t.stop()); if (video) video.srcObject = null; } screens.clear(); }};
}
