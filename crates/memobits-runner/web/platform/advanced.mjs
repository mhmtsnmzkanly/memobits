// Optional browser capabilities. All authority is supplied by the page policy.
export function install(ctx) {
    const policy = ctx.policy.advanced ?? {};
    const tasks = new Map(), devices = new Map(), screens = new Map();
    let closed = false;
    const enc = new TextEncoder();
    function run(id, fn) {
        if (id <= 0 || tasks.has(id)) throw 2;
        if (tasks.size >= 16) throw 4;
        const ac = new AbortController();
        tasks.set(id, ac);
        const timer = setTimeout(() => ac.abort(), 10000);
        Promise.resolve().then(() => fn(ac.signal)).then(value => {
            if (!closed && !ac.signal.aborted) {
                if (value instanceof Uint8Array) ctx.emit(2,id,0,"",value);
                else ctx.emit(2, id, 0, value ?? "");
            }
            else if (!closed) ctx.emit(2, id, 3);
        }, error => {
            if (!closed) ctx.emit(2, id, [1,2,4,5].includes(error) ? error : 3);
        }).finally(() => {
            clearTimeout(timer);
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
    async function disposeDevice(kind, resource) {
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
            run(id, async signal => {
                if (route.auth === true) {
                    if (typeof ctx.hostServices.credentials !== "function") throw 1;
                    const authorization = await ctx.hostServices.credentials(a, signal);
                    if (typeof authorization !== "string" || authorization.length > 4096) throw 1;
                    headers.set("Authorization", authorization);
                }
                const r = await fetch(url, {method:route.method, headers, credentials, redirect:"error",
                    referrerPolicy:"no-referrer", signal, body:route.method === "POST" ? text : undefined});
                if (!r.ok) throw 3;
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
                    return await blob.text();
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
        } else if (op === 640) {
            ctx.need("advanced.svg");
            const [, parent, width, height] = args;
            if (width < 1 || height < 1 || width > 2048 || height > 2048) throw 2;
            const el = document.createElementNS("http://www.w3.org/2000/svg","svg");
            el.setAttribute("viewBox", `0 0 ${width} ${height}`);
            el.setAttribute("width", String(width)); el.setAttribute("height", String(height));
            el.setAttribute("role","img");
            ctx.add(id,parent,"svg",el);
        } else if (op === 641) {
            ctx.need("advanced.svg");
            const [,parent,x,y,width,height] = args;
            if (!/^#[0-9a-fA-F]{6}$/.test(text)) throw 2;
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
            ctx.node(id,"svg").el.setAttribute("aria-label",text);
        } else if (op === 650) {
            ctx.need("advanced.devices");
            const spec = policy.devices?.[String(a)];
            if (!spec || !["serial","usb","bluetooth"].includes(spec.kind)) throw 1;
            if (devices.has(b) || b <= 0 || devices.size >= 4) throw 2;
            run(id, async signal => {
                let resource;
                try {
                    if (spec.kind === "serial") {
                        if (!navigator.serial || !Array.isArray(spec.filters) ||
                            !spec.filters.length || !Number.isInteger(spec.baudRate) ||
                            spec.baudRate < 1200 || spec.baudRate > 115200) throw 1;
                        resource = await navigator.serial.requestPort({filters:spec.filters});
                        await resource.open({baudRate:spec.baudRate});
                    } else if (spec.kind === "usb") {
                        if (!navigator.usb || !Array.isArray(spec.filters) || !spec.filters.length) throw 1;
                        resource = await navigator.usb.requestDevice({filters:spec.filters});
                        await resource.open();
                    } else {
                        if (!navigator.bluetooth || typeof spec.service !== "string") throw 1;
                        resource = await navigator.bluetooth.requestDevice({filters:[{services:[spec.service]}]});
                        await resource.gatt.connect();
                    }
                    if (closed || signal.aborted || devices.has(b)) throw 3;
                    devices.set(b,{kind:spec.kind,resource,spec});
                    return "";
                } catch (error) {
                    await disposeDevice(spec.kind,resource);
                    throw error;
                }
            });
        } else if (op === 651) {
            ctx.need("advanced.devices");
            const dev = devices.get(a);
            if (!dev) throw 2;
            run(id, async () => {
                devices.delete(a);
                await disposeDevice(dev.kind,dev.resource);
                return "";
            });
        } else if (op === 652) {
            ctx.need("advanced.devices");
            const dev = devices.get(a);
            if (!dev || dev.kind !== "bluetooth" || typeof dev.spec.characteristic !== "string") throw 2;
            run(id, async signal => {
                const service = await dev.resource.gatt.getPrimaryService(dev.spec.service);
                const characteristic = await service.getCharacteristic(dev.spec.characteristic);
                const value = await characteristic.readValue();
                if (signal.aborted) throw 3;
                if (value.byteLength > 512) throw 4;
                return Array.from(new Uint8Array(value.buffer,value.byteOffset,value.byteLength),
                    x=>x.toString(16).padStart(2,"0")).join("");
            });
        } else if (op === 653) {
            ctx.need("advanced.devices");
            const dev = devices.get(a);
            if (!dev || !["serial","usb"].includes(dev.kind) || b < 1 || b > 512) throw 2;
            run(id, async signal => {
                let bytes;
                if (dev.kind === "serial") {
                    if (!dev.resource.readable || dev.resource.readable.locked) throw 2;
                    const reader = dev.resource.readable.getReader();
                    const abort = () => void reader.cancel().catch(() => {});
                    signal.addEventListener("abort",abort,{once:true});
                    try {
                        const {value,done} = await reader.read();
                        if (done || !value || value.length > b) throw 4;
                        bytes = value;
                    } finally {
                        signal.removeEventListener("abort",abort);
                        reader.releaseLock();
                    }
                } else {
                    const {interfaceNumber,endpointNumber} = dev.spec;
                    if (!Number.isInteger(interfaceNumber) || interfaceNumber < 0 || interfaceNumber > 255 ||
                        !Number.isInteger(endpointNumber) || endpointNumber < 1 || endpointNumber > 15) throw 1;
                    await dev.resource.claimInterface(interfaceNumber);
                    const result = await dev.resource.transferIn(endpointNumber,b);
                    if (result.status !== "ok" || !result.data) throw 3;
                    bytes = new Uint8Array(result.data.buffer,result.data.byteOffset,result.data.byteLength);
                }
                if (signal.aborted) throw 3;
                return Array.from(bytes,x=>x.toString(16).padStart(2,"0")).join("");
            });
        } else if (op === 660 || op === 661) {
            ctx.need("advanced.webauthn");
            if (typeof ctx.hostServices.publicKey !== "function") throw 1;
            run(id, async signal => {
                // The trusted application supplies fresh challenge and RP options.
                const publicKey = await ctx.hostServices.publicKey(a, signal, op === 661 ? "create" : "get");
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
                try {
                    encoder.configure({codec:"vp8",width:canvas.width,height:canvas.height,bitrate:100000});
                    encoder.encode(frame,{keyFrame:true});
                    await encoder.flush();
                    if (signal.aborted) throw 3;
                    if (failure) throw failure;
                    const bytes = new Uint8Array(size); let pos = 0;
                    for (const c of chunks) { bytes.set(c,pos); pos += c.length; }
                    return bytes;
                } finally { frame.close(); if (encoder.state !== "closed") encoder.close(); }
            });
        } else if (op === 671) {
            ctx.need("advanced.screen");
            if (a <= 0 || screens.has(a) || screens.size >= 2) throw 2;
            run(id, async signal => {
                if (!navigator.mediaDevices?.getDisplayMedia) throw 1;
                const stream = await navigator.mediaDevices.getDisplayMedia({video:true,audio:false});
                if (signal.aborted || closed || screens.has(a)) {
                    stream.getTracks().forEach(t=>t.stop()); throw 3;
                }
                const video = document.createElement("video");
                video.muted = true; video.srcObject = stream;
                try { await video.play(); } catch (e) { stream.getTracks().forEach(t=>t.stop()); throw e; }
                if (signal.aborted || closed) { stream.getTracks().forEach(t=>t.stop()); throw 3; }
                screens.set(a,{stream,video});
                return "";
            });
        } else if (op === 672) {
            ctx.need("advanced.screen");
            const screen = screens.get(id), canvas = ctx.node(a,"canvas2d").el;
            if (!screen || !canvas.getContext("2d")) throw 2;
            canvas.getContext("2d").drawImage(screen.video,0,0,canvas.width,canvas.height);
        } else if (op === 673) {
            ctx.need("advanced.screen");
            const screen = screens.get(id);
            if (!screen) throw 2;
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
                    const gather = pc => pc.iceGatheringState === "complete" ? Promise.resolve() :
                        new Promise(resolve=>pc.addEventListener("icegatheringstatechange",()=>{
                            if (pc.iceGatheringState === "complete" || signal.aborted) resolve();
                        }));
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
        } else if (op === 680) {
            ctx.need("advanced.jobs");
            if (typeof ctx.hostServices.runJob !== "function") throw 1;
            run(id, signal => ctx.hostServices.runJob(a,text,signal));
        } else if (op === 630) {
            ctx.need("advanced.persistence");
            run(id, async () => await navigator.storage.persist() ? "granted" : "denied");
        } else throw 2;
    }
    return {command, close() { closed = true; for (const ac of tasks.values()) ac.abort(); tasks.clear(); for (const dev of devices.values()) void disposeDevice(dev.kind,dev.resource); devices.clear(); for (const {stream,video} of screens.values()) { stream.getTracks().forEach(t=>t.stop()); video.srcObject = null; } screens.clear(); }};
}
