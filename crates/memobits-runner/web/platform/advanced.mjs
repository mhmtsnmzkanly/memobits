// Optional browser capabilities. All authority is supplied by the page policy.
export function install(ctx) {
    const policy = ctx.policy.advanced ?? {};
    const tasks = new Map();
    let closed = false;
    const enc = new TextEncoder();
    function run(id, fn) {
        if (id <= 0 || tasks.has(id)) throw 2;
        if (tasks.size >= 16) throw 4;
        const ac = new AbortController();
        tasks.set(id, ac);
        const timer = setTimeout(() => ac.abort(), 10000);
        Promise.resolve().then(() => fn(ac.signal)).then(value => {
            if (!closed && !ac.signal.aborted) ctx.emit(2, id, 0, value ?? "");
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
            if (b < 0 || b > 65535 || enc.encode(text).length > 4096 || (route.method === "GET" && text)) throw 2;
            // The numeric selector is encoded as a query parameter on the approved URL.
            url.searchParams.set("item", String(b));
            const headers = new Headers();
            for (const [k,v] of Object.entries(route.headers ?? {})) {
                if (!["authorization","content-type","accept"].includes(k.toLowerCase()) || typeof v !== "string") throw 1;
                headers.set(k,v);
            }
            const credentials = route.cookies === true && url.origin === location.origin ? "same-origin" : "omit";
            run(id, async signal => {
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
        } else if (op === 630) {
            ctx.need("advanced.persistence");
            run(id, async () => await navigator.storage.persist() ? "granted" : "denied");
        } else throw 2;
    }
    return {command, close() { closed = true; for (const ac of tasks.values()) ac.abort(); tasks.clear(); }};
}
