import {createServer} from "node:http";
import {join} from 'node:path';
import {spawn} from 'node:child_process';
export async function runBrowser(cases,dir) {
  const capabilityCheck=`function checkCapability(c,module,digest) {
    let denied=false, calls=0;
    try { new WebAssembly.Instance(module,{}); } catch(e) { if(e instanceof TypeError || e instanceof WebAssembly.LinkError) denied=true; else throw e; }
    const instance=new WebAssembly.Instance(module,{'memobits:console':{write_i32(value){if(value!==7) throw Error('value'); calls++; return 0;}}});
    if(!denied || instance.exports.main()!==42 || calls!==1) throw Error('capability check failed');
    return {id:c.id,sha256:digest,missing_import_rejected:denied,granted_calls:calls};
  }`;
  const script=`
${capabilityCheck}
const cases=${JSON.stringify(cases)};
async function execute(c) {
 const bytes=Uint8Array.from(atob(c.bytes), x=>x.charCodeAt(0));
 const digest=Array.from(new Uint8Array(await crypto.subtle.digest('SHA-256',bytes)),x=>x.toString(16).padStart(2,'0')).join('');
 if(digest!==c.sha256) throw Error('hash mismatch');
 const module=await WebAssembly.compile(bytes);
 if(c.capability) return checkCapability(c,module,digest);
 const samples=[];
 for(let i=0;i<6;i++) {
   const instance=new WebAssembly.Instance(module);
   const start=performance.now(); const value=instance.exports.main(); const ms=performance.now()-start;
   if(value!==42) throw Error('result '+value);
   if(i) samples.push(ms);
 }
 return {id:c.id,sha256:digest,samples_ms:samples};
}
(async()=>{
 const results=[];
 for(const c of cases) {
   results.push({...await execute(c),kind:'chromium-page'});
   const worker=new Worker('/worker.js');
   const result=await new Promise((resolve,reject)=>{worker.onmessage=e=>e.data.error?reject(Error(e.data.error)):resolve(e.data); worker.onerror=reject; worker.postMessage(c);});
   worker.terminate(); results.push({...result,kind:'chromium-worker'});
 }
 await fetch('/results',{method:'POST',body:JSON.stringify({results,agent:navigator.userAgent})});
})().catch(e=>fetch('/results',{method:'POST',body:JSON.stringify({error:String(e)})}));
`;
  const worker=`
${capabilityCheck}
async function execute(c) {
 const bytes=Uint8Array.from(atob(c.bytes),x=>x.charCodeAt(0));
 const digest=Array.from(new Uint8Array(await crypto.subtle.digest('SHA-256',bytes)),x=>x.toString(16).padStart(2,'0')).join('');
 if(digest!==c.sha256) throw Error('hash mismatch');
 const module=await WebAssembly.compile(bytes), samples=[];
 if(c.capability) return checkCapability(c,module,digest);
 for(let i=0;i<6;i++) {
 const instance=new WebAssembly.Instance(module);
 const start=performance.now(); const value=instance.exports.main(); const ms=performance.now()-start;
 if(value!==42) throw Error('result '+value);
 if(i) samples.push(ms);
 }
 return {id:c.id,sha256:digest,samples_ms:samples};
}
onmessage=async e=>{try{postMessage(await execute(e.data));}catch(err){postMessage({error:String(err)});}};`;
  let finish, fail;
  const done=new Promise((resolve,reject)=>{finish=resolve;fail=reject;});
  const server=createServer((req,res)=>{
    if(req.url==='/results' && req.method==='POST') {
      let body=''; req.on('data',x=>body+=x); req.on('end',()=>{res.end('ok');try{finish(JSON.parse(body));}catch(e){fail(e);}}); return;
    }
    res.setHeader('Cross-Origin-Opener-Policy','same-origin');
    res.setHeader('Cross-Origin-Embedder-Policy','require-corp');
    res.setHeader('Content-Type',req.url==='/'?'text/html':'text/javascript');
    res.end(req.url==='/'?'<!doctype html><script src="/run.js"></script>':req.url==='/worker.js'?worker:script);
  });
  await new Promise(r=>server.listen(0,'127.0.0.1',r));
  const browser=spawn(process.env.CHROMIUM??'chromium',['--headless',...(process.getuid?.()===0?['--no-sandbox']:[]),
    '--disable-gpu','--disable-dev-shm-usage','--no-first-run','--user-data-dir='+join(dir,'browser-profile'),
    'http://127.0.0.1:'+server.address().port+'/'],{stdio:'ignore'});
  browser.on('error',fail);
  const timer=setTimeout(()=>fail(Error('Chromium timeout')),120000);
  try {
    const result=await done;
    if(result.error) throw Error(result.error);
    return result.results.map(r=>({...r,user_agent:result.agent}));
  } finally {clearTimeout(timer);browser.kill();server.close();}
}
