// Exercise shell shutdown while a candidate restore is suspended.
import {readFileSync} from 'node:fs';
import {runInNewContext} from 'node:vm';
import assert from 'node:assert/strict';
import {validateFrame} from '../web/render.mjs';
const source=readFileSync(new URL('../web/boot.mjs',import.meta.url),'utf8')
  .replace(/^import.*$/gm,'').replaceAll('import.meta.url',"'http://localhost/'")
  .replace('void boot();','this.ready=boot(); this.restore=()=>operation("load");');
const config=JSON.parse(readFileSync(new URL('../../../examples/games/game-lab/game.json',import.meta.url)));
function mock(invalid=false) {
  const elements=new Map(), events=new Map(), listeners=new Map(), log=[];
  const get=id=>{
    if(!elements.has(id)) elements.set(id,{parentElement:{},addEventListener(n,f){listeners.set(id+':'+n,f);}});
    return elements.get(id);
  };
  let resume, opened=0;
  const barrier=new Promise(resolve=>resume=resolve);
  const frame=new Uint32Array(16); frame[0]=1; frame[8]=100;
  const ctx={
    document:{body:{dataset:{}},getElementById:get,querySelectorAll:()=>[],addEventListener(){}},
    window:{addEventListener(n,f){events.set(n,f);}},
    requestAnimationFrame:()=>1,cancelAnimationFrame(){},
    fetch:async()=>new Response(invalid?'{}':JSON.stringify(config)),
    location:{reload:()=>log.push('reload')},
    performance,URL,Blob,Uint32Array,AbortController,AbortSignal,Response,validateFrame,
    localStorage:{getItem:()=> '[1,2,3]'},
    createRenderer:async()=>({close:()=>log.push('renderer closed')}),
    openWorkerSession:async(_wasm,{signal})=>{
      signal.throwIfAborted();
      const n=++opened;
      signal.addEventListener('abort',()=>log.push('aborted '+n),{once:true});
      return {start:async()=>{},query:async name=>name==='load_ok'?1:frame,
        load:async()=>{await barrier;},close:async()=>log.push('closed '+n),
        terminate:()=>log.push('terminated '+n)};
    }
  };
  runInNewContext(source,ctx);
  return {ctx,get,events,listeners,log,resume};
}
const bad=mock(true);
await bad.ctx.ready;
assert.match(bad.get('primary').textContent,/Reload/);
bad.get('primary').onclick();
assert.ok(bad.log.includes('reload'));
for(const reason of ['pagehide','contextloss']) {
  const m=mock();
  await m.ctx.ready;
  const restore=m.ctx.restore();
  await Promise.resolve();
  if(reason==='pagehide') m.events.get('pagehide')();
  else m.listeners.get('view:webglcontextlost')();
  const notice=m.get('notice').textContent;
  m.resume();
  await assert.rejects(restore);
  assert.ok(m.log.includes('aborted 1') && m.log.includes('aborted 2'));
  assert.ok(m.log.includes('closed 2'));
  assert.equal(m.get('notice').textContent,notice);
  assert.ok(!m.log.includes('closed 1'));
}
console.log('Shell startup retry and shutdown during restore passed.');
