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
    for(const key of await caches.keys()) if(key.startsWith(PREFIX) && key!==CACHE) await caches.delete(key);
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
