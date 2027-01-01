const assets = ["/", "/client.mjs", "/ledger.wasm", "/layout.css", "/sdk.mjs"];
self.addEventListener("install", e => e.waitUntil(
    caches.open("depot-v1").then(cache => cache.addAll(assets))));
self.addEventListener("activate", e => e.waitUntil(self.clients.claim()));
self.addEventListener("fetch", e => {
    const url = new URL(e.request.url);
    if (e.request.method !== "GET" || url.origin !== location.origin || !assets.includes(url.pathname)) return;
    e.respondWith(caches.open("depot-v1").then(async cache =>
        (await cache.match(url.pathname)) || fetch(e.request)));
});
