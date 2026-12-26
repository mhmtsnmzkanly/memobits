// Build replaces the two placeholders with the exact distribution and its hash.
const FILES = /* FILES */ [];
const VERSION = /* VERSION */ "";
const PREFIX = 'memobits-v2:' + encodeURIComponent(self.registration.scope) + ':';
const CACHE = PREFIX + VERSION;
const urls = FILES.map(name=>new URL(name,self.registration.scope).href);
const allowed = new Set(urls);
self.addEventListener('install',event=>{
  event.waitUntil((async()=>{
    const cache=await caches.open(CACHE);
    try { await cache.addAll(urls); }
    catch(error) { await caches.delete(CACHE); throw error; }
  })());
});
self.addEventListener('activate',event=>{
  event.waitUntil((async()=>{
    for(const key of await caches.keys()) if(key.startsWith(PREFIX) && key!==CACHE && key!==PREFIX+"background" && key!==PREFIX+"push" && key!==PREFIX+"push") await caches.delete(key);
    await self.clients.claim();
  })());
});
self.addEventListener('fetch',event=>{
  if(event.request.method!=='GET') return;
  const url=event.request.url===self.registration.scope ? new URL('index.html',self.registration.scope).href : event.request.url;
  if(!allowed.has(url)) return;
  event.respondWith((async()=>{
    const cache=await caches.open(CACHE);
    return (await cache.match(url)) || fetch(event.request);
  })());
});

// Only publisher-approved same-origin GET routes can be refreshed in background.
const background = /* BACKGROUND */ {};
const backgroundCache = PREFIX + "background";
self.addEventListener("sync",event=>{
  const match = /^memobits-refresh-([1-9][0-9]{0,5})$/.exec(event.tag);
  if (!match || !Object.hasOwn(background,match[1])) return;
  event.waitUntil((async()=>{
    const url = new URL(background[match[1]],self.registration.scope);
    if (url.origin !== self.location.origin) throw Error("invalid origin");
    const controller = new AbortController();
    const deadline = setTimeout(()=>controller.abort(),10000);
    try {
    const response = await fetch(url,{credentials:"omit",redirect:"error",signal:controller.signal});
    if (!response.ok || !response.body) throw Error("refresh failed");
    const reader=response.body.getReader(), chunks=[]; let size=0;
    try {
      for (;;) {
        const {done,value}=await reader.read();
        if (done) break;
        size+=value.length;
        if (size>4096) throw Error("response too large");
        chunks.push(value);
      }
    } finally { await reader.cancel().catch(()=>{}); }
    const cache=await caches.open(backgroundCache);
    await cache.put(new URL("background-"+match[1],self.registration.scope),
      new Response(new Blob(chunks),{headers:{"Content-Type":"text/plain;charset=utf-8"}}));
    } finally { clearTimeout(deadline); }
  })());
});

const pushPolicy = /* PUSH */ null;
self.addEventListener("push",event=>{
  if (!pushPolicy || !event.data) return;
  event.waitUntil((async()=>{
    const text=event.data.text();
    if (new TextEncoder().encode(text).length > 4096) return;
    const cache=await caches.open(PREFIX+"push");
    await cache.put(new URL("push-latest",self.registration.scope),
      new Response(text,{headers:{"Content-Type":"text/plain;charset=utf-8"}}));
    await self.registration.showNotification(pushPolicy.title,{body:text.slice(0,160)});
  })());
});
