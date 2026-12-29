// Run with Playwright on NODE_PATH. See tests/README.md.
const {chromium} = require('playwright');
const assert = require('node:assert/strict');
const http = require('node:http');
const fs = require('node:fs');
const path = require('node:path');
const crypto = require('node:crypto');
const {spawnSync} = require('node:child_process');
const args = process.argv.slice(2);
if (args.length !== 3) throw Error('Usage: browser.cjs BUILD_ROOT RUNTIME OUTPUT_JSON');
const [root, runtime, output] = args.map(a => path.resolve(a));
const ids = ['game-lab','mini-market','garden'];
const types = {'.html':'text/html','.mjs':'text/javascript','.js':'text/javascript',
  '.css':'text/css','.json':'application/json','.wasm':'application/wasm','.png':'image/png'};
const hash = b => crypto.createHash('sha256').update(b).digest('hex');
const results = {platform:process.platform, arch:process.arch, cases:[], replay:[]};
const pageErrors=[];
function serve(id, mode) {
  const site = path.join(root,id,'site');
  const replay = fs.readFileSync(path.join(root,id,'replay.wasm'));
  const server = http.createServer((req,res) => {
    const name = decodeURIComponent(new URL(req.url,'http://localhost').pathname);
    if (name === '/__replay.wasm') return res.writeHead(200,{'Content-Type':'application/wasm'}).end(replay);
    if (name === '/__replay-worker.js') return res.writeHead(200,{'Content-Type':'text/javascript'}).end(
      "onmessage=async e=>{try{const {instance}=await WebAssembly.instantiate(e.data,{});postMessage({value:instance.exports.main()})}catch(x){postMessage({error:String(x)})}}");
    if (name === '/game.json' && mode === 'gl') {
      const config = JSON.parse(fs.readFileSync(path.join(site,'game.json')));
      config.seed=42; config.renderer='gl'; config.grants=config.grants.map(x=>x==='draw.iso'?'draw.gl':x);
      return res.writeHead(200,{'Content-Type':'application/json'}).end(JSON.stringify(config));
    }
    if (name === '/game.json' && mode === 'bad-config' && !server.fixedConfig) {
      return res.writeHead(200,{'Content-Type':'application/json'}).end('{"version":0}');
    }
    if (name === '/game.json' && mode === 'deny') {
      const config = JSON.parse(fs.readFileSync(path.join(site,'game.json')));
      config.grants.push('draw.gl');
      return res.writeHead(200,{'Content-Type':'application/json'}).end(JSON.stringify(config));
    }
    const file=path.resolve(site,'.'+(name==='/'?'/index.html':name));
    if (!file.startsWith(site+path.sep)) return res.writeHead(403).end();
    fs.readFile(file,(err,b)=>err ? res.writeHead(404).end() :
      res.writeHead(200,{'Content-Type':types[path.extname(file)] || 'application/octet-stream'}).end(b));
  });
  return new Promise(resolve=>server.listen(0,'127.0.0.1',()=>resolve({server,url:'http://127.0.0.1:'+server.address().port})));
}
function percentile(values,p) {
  if (!values.length) return null;
  const sorted=values.slice().sort((a,b)=>a-b);
  return +sorted[Math.ceil((sorted.length-1)*p)].toFixed(2);
}
async function measure(page) {
  await page.evaluate(()=>{
    const m=window.__measurement={frames:[],latencies:[],renderIntervals:[],heap:[],start:performance.now()};
    let last=0, tick=-1, draws=+document.body.dataset.draws||0, drawTime=performance.now();
    function sample(now) {
      if (last) m.frames.push(now-last);
      last=now;
      const d=document.body.dataset;
      if (d.tick!==tick) { tick=d.tick; if (d.latency !== undefined) m.latencies.push(+d.latency); }
      if (+d.draws !== draws) {
        const elapsed=now-drawTime;
        if (elapsed>=0) m.renderIntervals.push(elapsed);
        draws=+d.draws; drawTime=now;
      }
      if (performance.memory) m.heap.push(performance.memory.usedJSHeapSize);
      m.raf=requestAnimationFrame(sample);
    }
    m.raf=requestAnimationFrame(sample);
  });
}
async function stopMeasure(page) {
  await page.waitForFunction(()=>window.__measurement.frames.length>=60,null,{timeout:90000});
  const m=await page.evaluate(()=>{
    const m=window.__measurement; cancelAnimationFrame(m.raf);
    return {...m,elapsed:performance.now()-m.start,data:{...document.body.dataset}};
  });
  return {elapsedMs:Math.round(m.elapsed),frameSamples:m.frames.length,
    frameMs:{p50:percentile(m.frames,.5),p95:percentile(m.frames,.95)},
    renderedChangeIntervalMs:{p50:percentile(m.renderIntervals,.5),p95:percentile(m.renderIntervals,.95)},
    turnMs:{p50:percentile(m.latencies,.5),p95:percentile(m.latencies,.95)},
    heapBytesApproximate:{p50:percentile(m.heap,.5),p95:percentile(m.heap,.95)},observed:m.data};
}
async function ready(page,url) {
  page.on('pageerror',e=>pageErrors.push(String(e)));
  // Observe guest positions only in the test page, with no production hook.
  await page.route('**/boot.mjs',async route=>{
    const response=await route.fetch();
    const body=(await response.text()).replace('function acceptFrame(frame) {',
      'function acceptFrame(frame) { window.__testPosition = [frame[12]|0, frame[14]|0]; if (window.__testTick > frame[2]) window.__resetSeen = true; window.__testTick = frame[2];');
    await route.fulfill({response,body});
  });
  await page.goto(url);
  await page.waitForFunction(()=>+document.body.dataset.draws>0,null,{timeout:30000});
}
async function replay(page,id) {
  const bytes=fs.readFileSync(path.join(root,id,'replay.wasm'));
  const module=new WebAssembly.Module(bytes);
  assert.deepEqual(WebAssembly.Module.imports(module),[]);
  const engines={};
  for (const engine of ['wasmi','wasmtime']) {
    const p=spawnSync(runtime,['run',path.join(root,id,'replay.wasm'),'--engine',engine],{encoding:'utf8'});
    assert.equal(p.status,0,p.stderr); assert.match(p.stdout,/i32\(42\)/); engines[engine]=42;
  }
  const browser=await page.evaluate(async()=>{
    const bytes=await (await fetch('/__replay.wasm')).arrayBuffer();
    const {instance}=await WebAssembly.instantiate(bytes,{});
    const value=instance.exports.main();
    const worker=new Worker('/__replay-worker.js');
    try {
      const answer=await new Promise((resolve,reject)=>{
        worker.onmessage=e=>e.data.error?reject(Error(e.data.error)):resolve(e.data.value);
        worker.onerror=reject; worker.postMessage(bytes,[bytes]);
      });
      return {page:value,worker:answer};
    } finally {worker.terminate();}
  });
  assert.deepEqual(browser,{page:42,worker:42});
  results.replay.push({id,sha256:hash(bytes),bytes:bytes.length,...engines,...browser});
}
async function pauseAndSettle(page, touch=false) {
  await page.evaluate(()=>{
    document.querySelector('#pause').addEventListener('click',()=>{
      window.__pauseTick=+document.body.dataset.tick;
    },{once:true,capture:true});
  });
  if (touch) await page.locator('#pause').tap();
  else await page.click('#pause');
  const tick=+(await settledTick(page));
  const atPause=await page.evaluate(()=>window.__pauseTick);
  assert.ok(tick>=atPause && tick-atPause<=4,'At most one dispatched turn may finish after pause');
  return String(tick);
}
async function settledTick(page) {
  await page.waitForFunction(async()=>{
    const tick=document.body.dataset.tick;
    await new Promise(resolve=>setTimeout(resolve,250));
    return tick===document.body.dataset.tick;
  });
  return page.locator('body').getAttribute('data-tick');
}
async function common(page) {
  await page.click('#primary');
  await page.waitForFunction(()=>document.body.dataset.stage==='1');
  await measure(page);
  const position=await page.evaluate(()=>window.__testPosition);
  const before=+(await page.locator('body').getAttribute('data-tick'));
  await page.keyboard.down('ArrowRight');
  await page.waitForFunction(t=>+document.body.dataset.tick>=t,before+12,{timeout:15000});
  const metrics=await stopMeasure(page);
  await page.keyboard.up('ArrowRight');
  assert.notDeepEqual(await page.evaluate(()=>window.__testPosition),position,'Keyboard must move the player');
  const tick=await pauseAndSettle(page);
  await page.waitForTimeout(150);
  assert.equal(await page.locator('body').getAttribute('data-tick'),tick);
  await page.click('#save');
  await page.waitForFunction(()=>document.querySelector('#notice').textContent.includes('Saved on'));
  await page.click('#load');
  await page.waitForFunction(()=>document.querySelector('#notice').textContent.includes('reopened'));
  return metrics;
}
async function startupRetry(browser) {
  const {server,url}=await serve('game-lab','bad-config');
  const page=await browser.newPage();
  try {
    await page.goto(url);
    await page.waitForFunction(()=>document.querySelector('#primary').textContent.includes('Reload'));
    server.fixedConfig=true;
    await page.click('#primary');
    await page.waitForFunction(()=>+document.body.dataset.draws>0);
  } finally { await page.close(); server.close(); }
}
async function labChecks(browser,id,mode) {
  const {server,url}=await serve(id,mode);
  const context=await browser.newContext({viewport:{width:1100,height:850},hasTouch:true});
  const page=await context.newPage();
  try {
    await ready(page,url);
    const metrics=await common(page);
    const key='memobits-playhouse:v1:'+id;
    const saved=await page.evaluate(k=>localStorage.getItem(k),key);
    assert.ok(saved);
    // A denied write must preserve the previous save.
    await page.evaluate(()=>{window.__setItem=Storage.prototype.setItem;
      Storage.prototype.setItem=function(){throw new DOMException('Denied','QuotaExceededError')};});
    await page.click('#save');
    await page.waitForFunction(()=>document.querySelector('#notice').textContent.includes('Could not save'));
    await page.evaluate(()=>{Storage.prototype.setItem=window.__setItem;});
    assert.equal(await page.evaluate(k=>localStorage.getItem(k),key),saved);
    // Structurally valid but invalid guest snapshot must leave active session intact.
    const tick=await pauseAndSettle(page);
    await page.evaluate(k=>localStorage.setItem(k,'[1,2,3]'),key);
    await page.click('#load');
    await page.waitForFunction(()=>document.querySelector('#notice').textContent.includes('rejected'));
    assert.equal(await page.locator('body').getAttribute('data-tick'),tick);
    if (id==='mini-market' || id==='game-lab') {
      const damaged=JSON.parse(saved);
      damaged[id==='mini-market'?313:308]=999;
      await page.evaluate(({k,v})=>localStorage.setItem(k,JSON.stringify(v)),{k:key,v:damaged});
      await page.evaluate(()=>{document.querySelector('#notice').textContent='';});
      await page.click('#load');
      await page.waitForFunction(()=>document.querySelector('#notice').textContent === 'Saved game was rejected. Current game kept.' ||
        document.querySelector('#notice').textContent.includes('Could not load'));
      assert.equal(await page.locator('body').getAttribute('data-tick'),tick);
      assert.equal(await page.locator('#primary').textContent(),'Resume →');
    }
    await page.click('#primary'); // resume
    const oldPosition=await page.evaluate(()=>window.__testPosition);
    const moveKey=oldPosition[0]>0?'ArrowLeft':'ArrowRight';
    await page.keyboard.down(moveKey);
    try { await page.waitForFunction(p=>window.__testPosition.some((v,i)=>v!==p[i]),oldPosition); }
    finally { await page.keyboard.up(moveKey); }
    await page.evaluate(()=>{window.__resetSeen=false;});
    await page.click('#restart');
    await page.waitForFunction(()=>document.body.dataset.stage==='1' && window.__resetSeen);
    // Real touch input with a held pointer, including release.
    const button=page.locator('[data-bit="2"]');
    await button.scrollIntoViewIfNeeded();
    const box=await button.boundingBox(); assert.ok(box);
    const cdp=await context.newCDPSession(page);
    const x=box.x+box.width/2,y=box.y+box.height/2;
    const touchTick=+(await page.locator('body').getAttribute('data-tick'));
    await cdp.send('Input.dispatchTouchEvent',{type:'touchStart',touchPoints:[{x,y}]});
    await page.waitForFunction(t=>+document.body.dataset.tick>=t,touchTick+8);
    await cdp.send('Input.dispatchTouchEvent',{type:'touchEnd',touchPoints:[]});
    await page.locator('#touch-action').tap();
    await page.waitForFunction(()=>document.body.dataset.stage==='2');
    await page.click('#restart');
    await page.waitForFunction(()=>document.body.dataset.stage==='1');
    const priorWidth=await page.locator('#view').evaluate(el=>el.getBoundingClientRect().width);
    await page.setViewportSize({width:820,height:700});
    await page.waitForFunction(w=>Math.abs(document.querySelector('#view').getBoundingClientRect().width-w)>1,priorWidth);
    await page.evaluate(()=>{
      const proto=AudioContext.prototype, original=proto.createOscillator;
      proto.createOscillator=function(...args){window.__audioState=this.state; return original.apply(this,args);};
    });
    await page.click('#settings');
    await page.locator('#sound').check();
    await page.waitForFunction(()=>window.__audioState==='running');
    await page.locator('#settings-dialog button').last().click();
    if (mode==='gl') {
      const lost=await page.evaluate(()=>{
        const gl=document.querySelector('#view').getContext('webgl2');
        const ext=gl?.getExtension('WEBGL_lose_context'); if (!ext) return false;
        ext.loseContext(); return true;
      });
      assert.ok(lost,'WEBGL_lose_context unavailable');
      await page.waitForFunction(()=>document.querySelector('#notice').textContent.includes('Graphics context lost'));
    }
    return {id,mode,metrics,checks:['pause','save','restore','denied write','invalid restore','restart','touch','finish','resize','sound opt-in',...(mode==='gl'?['context loss']:[])]};
  } finally {await context.close(); server.close();}
}
async function mobile(browser,id) {
  const {server,url}=await serve(id,'normal');
  const context=await browser.newContext({viewport:{width:390,height:844},deviceScaleFactor:2,isMobile:true,hasTouch:true});
  const page=await context.newPage();
  try {
    await ready(page,url);
    await page.locator('#primary').tap();
    await page.waitForFunction(()=>document.body.dataset.stage==='1');
    await measure(page);
    const button=page.locator('[data-bit="2"]');
    await button.scrollIntoViewIfNeeded();
    const b=await button.boundingBox(); assert.ok(b);
    const cdp=await context.newCDPSession(page);
    const position=await page.evaluate(()=>window.__testPosition);
    await cdp.send('Input.dispatchTouchEvent',{type:'touchStart',touchPoints:[{x:b.x+b.width/2,y:b.y+b.height/2}]});
    const metrics=await stopMeasure(page);
    await cdp.send('Input.dispatchTouchEvent',{type:'touchEnd',touchPoints:[]});
    assert.notDeepEqual(await page.evaluate(()=>window.__testPosition),position,'Touch must move the player');
    const tick=await pauseAndSettle(page,true);
    await page.waitForTimeout(150);
    assert.equal(await page.locator('body').getAttribute('data-tick'),tick);
    return {id,mode:'mobile emulation',metrics,checks:['touch movement','pause']};
  } finally {await context.close(); server.close();}
}
(async()=>{
  const browser=await chromium.launch({headless:true,args:['--no-sandbox','--enable-webgl','--use-gl=angle','--use-angle=swiftshader','--enable-unsafe-swiftshader']});
  results.chromium=browser.version(); results.graphics='SwiftShader requested; software rendering';
  try {
    if (process.env.GAME_FOCUSED) { await labChecks(browser,'game-lab','iso'); return; }
    await startupRetry(browser);
    for (const id of ids) {
      console.log('Desktop',id);
      const {server,url}=await serve(id,'normal');
      const page=await browser.newPage({viewport:{width:1200,height:900}});
      try {
        await page.goto(url); await replay(page,id);
        await ready(page,url);
        const metrics=await common(page);
        results.cases.push({id,mode:'desktop',metrics});
      } finally {await page.close(); server.close();}
    }
    {
      const {server,url}=await serve('colony','normal');
      const page=await browser.newPage();
      try {await page.goto(url); await replay(page,'colony');}
      finally {await page.close(); server.close();}
    }
    for (const id of ids) { console.log('Mobile',id); results.cases.push(await mobile(browser,id)); }
    for (const mode of ['iso','gl']) { console.log('Lab',mode); results.cases.push(await labChecks(browser,'game-lab',mode)); }
    const {server,url}=await serve('game-lab','deny');
    const page=await browser.newPage();
    try {
      await page.goto(url);
      await page.waitForFunction(()=>document.querySelector('#notice').textContent.includes('Invalid game configuration'));
      results.cases.push({id:'game-lab',mode:'deny',checks:['incompatible grants rejected']});
    } finally {await page.close(); server.close();}
    assert.deepEqual(pageErrors,[],'Browser page errors');
  } finally {await browser.close(); fs.writeFileSync(output,JSON.stringify({...results,pageErrors},null,2)+'\n');}
})().catch(e=>{console.error(e);process.exitCode=1;});
