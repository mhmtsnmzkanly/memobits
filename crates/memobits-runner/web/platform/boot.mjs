import { ensureResponseOk } from "./http-response.mjs";
import { start } from "./session.mjs";
import { createJobPool } from "./jobs.mjs";
const root = document.getElementById("app"),
    status = document.getElementById("startup");
let session, pool;
function failed(error) {
    session?.close(); pool?.close();
    status.hidden = false;
    status.textContent = "Application could not continue: " + String(error.message || error);
}
async function load(name, kind) {
    const response = await fetch(new URL(name, import.meta.url), {
        credentials: "same-origin",
        redirect: "error",
    });
    await ensureResponseOk(response, Error("Unable to load " + name));
    return kind === "json" ? response.json() : response.arrayBuffer();
}
try {
    const [bytes, descriptor, policy] = await Promise.all([
        load("app.wasm", "bytes"),
        load("app.web.json", "json"),
        load("policy.json", "json"),
    ]);
    if (typeof policy.title === "string" && policy.title.length <= 80) document.title = policy.title;
    const entries = {};
    for (const id of Object.keys(policy.jobs ?? {})) {
        if (!/^[1-9][0-9]{0,5}$/.test(id)) throw Error("invalid job");
        entries[id] = {bytes:await load("job-"+id+".wasm","bytes"),
            descriptor:await load("job-"+id+".web.json","json")};
    }
    if (Object.keys(entries).length) pool = createJobPool(entries);
    async function request(kind, id, body, signal) {
        const path = policy.hostRoutes?.[kind]?.[String(id)];
        if (typeof path !== "string") throw 1;
        const url = new URL(path, location.href);
        if (url.origin !== location.origin || url.username || url.password || url.hash) throw 1;
        const response = await fetch(url,{method:body === undefined ? "GET" : "POST",
            credentials:"same-origin",redirect:"error",signal,
            headers:body === undefined ? {} : {"Content-Type":"application/json"},
            body:body === undefined ? undefined : JSON.stringify(body)});
        await ensureResponseOk(response);
        const reader = response.body?.getReader();
        if (!reader) throw 3;
        const chunks = []; let size=0;
        try {
            for (;;) {
                const {done,value}=await reader.read();
                if (done) break;
                size += value.length;
                if (size > 65536) throw 4;
                chunks.push(value);
            }
        } finally { await reader.cancel().catch(()=>{}); }
        const bytes = new Uint8Array(size); let pos=0;
        for (const c of chunks) { bytes.set(c,pos); pos+=c.length; }
        return JSON.parse(new TextDecoder("utf-8",{fatal:true}).decode(bytes));
    }
    const hostServices = {
        runJob:pool ? (id,text,signal)=>pool.runJob(id,text,signal) : undefined,
        credentials:(id,signal)=>request("credentials",id,undefined,signal).then(x=>x.authorization),
        signal:(id,offer,signal)=>request("rtc",id,offer,signal),
        push:(id,subscription,signal)=>request("push",id,subscription,signal),
        publicKey:async (id,signal,kind)=>{
            const options = await request(kind === "create" ? "register" : "authenticate",id,undefined,signal);
            // JSON representations carry base64url binary fields.
            if (kind === "create" && PublicKeyCredential.parseCreationOptionsFromJSON)
                return PublicKeyCredential.parseCreationOptionsFromJSON(options);
            if (kind === "get" && PublicKeyCredential.parseRequestOptionsFromJSON)
                return PublicKeyCredential.parseRequestOptionsFromJSON(options);
            throw 1;
        }
    };
    session = await start(bytes, descriptor, root, policy, {
        worker: true, hostServices,
        onError: failed,
        onResult: () => {
            status.hidden = true;
        },
    });
    if (policy.pwa === true) {
        const link = document.createElement("link");
        link.rel = "manifest";
        link.href = "./manifest.webmanifest";
        document.head.append(link);
        if ("serviceWorker" in navigator && window.isSecureContext) {
            navigator.serviceWorker
                .register("./offline.js", { scope: "./", updateViaCache: "none" })
                .catch((error) => {
                    console.warn("Offline registration failed", error);
                });
        }
    }
} catch (error) {
    failed(error);
}
window.addEventListener("pagehide", () => { session?.close(); pool?.close(); }, { once: true });

window.addEventListener("pageshow", (event) => {
    if (event.persisted) location.reload();
});
