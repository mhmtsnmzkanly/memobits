import { start } from "./session.mjs";
const root = document.getElementById("app"),
    status = document.getElementById("startup");
let session;
function failed(error) {
    session?.close();
    status.hidden = false;
    status.textContent = "Application could not continue: " + String(error.message || error);
}
async function load(name, kind) {
    const response = await fetch(new URL(name, import.meta.url), {
        credentials: "same-origin",
        redirect: "error",
    });
    if (!response.ok) throw Error("Unable to load " + name);
    return kind === "json" ? response.json() : response.arrayBuffer();
}
try {
    const [bytes, descriptor, policy] = await Promise.all([
        load("app.wasm", "bytes"),
        load("app.web.json", "json"),
        load("policy.json", "json"),
    ]);
    if (typeof policy.title === "string" && policy.title.length <= 80) document.title = policy.title;
    session = await start(bytes, descriptor, root, policy, {
        worker: true,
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
window.addEventListener("pagehide", () => session?.close(), { once: true });

window.addEventListener("pageshow", (event) => {
    if (event.persisted) location.reload();
});
