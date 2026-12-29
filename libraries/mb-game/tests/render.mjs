// Run with Node and Playwright available on NODE_PATH. Screenshots are optional.
import {createRequire} from 'node:module';
import {createServer} from 'node:http';
import {readFile} from 'node:fs/promises';
import {fileURLToPath} from 'node:url';
import path from 'node:path';
import assert from 'node:assert/strict';
const require=createRequire(import.meta.url);
const {chromium}=require('playwright');
const root=path.resolve(path.dirname(fileURLToPath(import.meta.url)),'..');
const files=new Map([
  ['/render.mjs',[path.join(root,'web/render.mjs'),'text/javascript']],
  ...['atlas.png','palette.png','models.json'].map(n=>['/assets/'+n,[path.join(root,'art/assets',n),n.endsWith('.png')?'image/png':'application/json']])
]);
const server=createServer(async(req,res)=>{
  if(req.url==='/') {res.setHeader('Content-Type','text/html');res.end('<!doctype html><title>Renderer verification</title><canvas></canvas>');return;}
  const f=files.get(req.url);
  if(!f) {res.writeHead(404).end();return;}
  try {res.setHeader('Content-Type',f[1]);res.end(await readFile(f[0]));}
  catch {res.writeHead(500).end();}
});
await new Promise(r=>server.listen(0,'127.0.0.1',r));
let browser;
try {
  browser=await chromium.launch({headless:true,args:['--enable-webgl','--use-gl=angle','--use-angle=swiftshader','--enable-unsafe-swiftshader']});
  const page=await browser.newPage({viewport:{width:960,height:600}});
  const errors=[];
  page.on('pageerror',e=>errors.push(e.message));
  await page.goto('http://127.0.0.1:'+server.address().port);
  for(const renderer of ['iso','gl']) {
    const result=await page.evaluate(async renderer=>{
      const {createRenderer}=await import('/render.mjs');
      const old=document.querySelector('canvas'), canvas=document.createElement('canvas');
      old.replaceWith(canvas);
      const r=await createRenderer(canvas,{renderer});
      const objects=[
        [11,-2000,-200,0,1000,200,1000],[14,0,-200,0,1000,200,1000],
        [10,-3000,1000,-2500,1000,1200,1000],[3,2500,1200,-2000,850,1400,850],
        [5,-2200,700,1800,900,900,650],[1,0,650,0,300,650,300],
        [4,1500,300,1000,250,300,250],[2,0,650,-1800,300,650,300]
      ];
      const w=new Uint32Array(16+objects.length*10);
      w[0]=1; w[8]=100; w[15]=objects.length;
      objects.forEach(([id,x,y,z,hx,hy,hz],j)=>{
        const i=16+10*j;
        w.set([id,x,y,z,hx,hy,hz,1,480+(x-z)*.04,300+(x+z)*.02-y*.04],i);
      });
      r.draw(w,0); r.draw(w,1);
      let terrainLayerStable=true;
      if(renderer==='iso') {
        const ctx=canvas.getContext('2d');
        const before=ctx.getImageData(0,0,canvas.width,canvas.height).data;
        const reordered=w.slice();
        reordered.set(w.subarray(36),16);
        reordered.set(w.subarray(16,36),w.length-20);
        r.draw(reordered,1);
        const after=ctx.getImageData(0,0,canvas.width,canvas.height).data;
        terrainLayerStable=before.every((v,i)=>v===after[i]);
      }
      const sample=new OffscreenCanvas(96,60), sc=sample.getContext('2d');
      sc.drawImage(canvas,0,0,96,60);
      const pixels=sc.getImageData(0,0,96,60).data, colors=new Set();
      for(let i=0;i<pixels.length;i+=4) colors.add(pixels[i]+','+pixels[i+1]+','+pixels[i+2]);
      const glError=renderer==='gl' ? canvas.getContext('webgl2').getError() : 0;
      window.rendererUnderTest=r; window.frameUnderTest=w;
      const stats=r.stats();
      let denied=false;
      try {r.draw(new Uint32Array([1]));} catch {denied=true;}
      return {stats,denied,colors:colors.size,glError,terrainLayerStable};
    },renderer);
    assert.equal(result.stats.draws,renderer==='iso'?3:2); assert.ok(result.denied);
    assert.ok(result.terrainLayerStable,'Terrain must remain behind raised objects');
    assert.ok(result.colors>20,'Scene must contain varied rendered colors');
    assert.equal(result.glError,0,'WebGL must report no errors');
    assert.ok(result.stats.handles>0);
    if(renderer==='gl') assert.ok(result.stats.batches>0);
    if(process.env.RENDER_SCREENSHOTS) await page.screenshot({path:path.join(process.env.RENDER_SCREENSHOTS,renderer+'.png')});
    if(renderer==='gl') {
      const normal=await page.evaluate(async()=>{
        const {createRenderer}=await import('/render.mjs');
        const canvas=document.querySelector('canvas'), gl=canvas.getContext('webgl2');
        window.rendererUnderTest.close();
        const unbound=gl.getParameter(gl.CURRENT_PROGRAM)===null;
        const fresh=await createRenderer(canvas,{renderer:'gl'});
        fresh.draw(window.frameUnderTest);
        window.rendererUnderTest=fresh;
        return {unbound, error:gl.getError(), draws:fresh.stats().draws};
      });
      assert.deepEqual(normal,{unbound:true,error:0,draws:1});
    }
    const end=await page.evaluate(async renderer=>{
      const r=window.rendererUnderTest;
      let lost=false;
      if(renderer==='gl') {
        const gl=document.querySelector('canvas').getContext('webgl2');
        const ext=gl.getExtension('WEBGL_lose_context');
        if(ext) {
          const event=new Promise(resolve=>document.querySelector('canvas').addEventListener('webglcontextlost',resolve,{once:true}));
          ext.loseContext(); await event;
          try {r.draw(window.frameUnderTest);} catch {lost=true;}
        }
      }
      r.close(); r.close();
      let closed=false;
      try {r.draw(window.frameUnderTest);} catch {closed=true;}
      return {stats:r.stats(),closed,lost};
    },renderer);
    assert.equal(end.stats.handles,0); assert.ok(end.closed);
    if(renderer==='gl') assert.ok(end.lost);
    console.log(renderer,JSON.stringify(result.stats),JSON.stringify(end));
  }
  // Each failure must reject without preventing a subsequent valid renderer.
  for (const [asset, body, status] of [
    ['atlas.png','missing',404], ['palette.png','not a PNG',200],
    ['models.json','{"version":1,"models":[]}',200]
  ]) {
    await page.route('**/assets/'+asset,route=>route.fulfill({status,body}));
    const denied=await page.evaluate(async asset=>{
      const {createRenderer}=await import('/render.mjs');
      const canvas=document.createElement('canvas');
      try {const r=await createRenderer(canvas,{renderer:asset==='atlas.png'?'iso':'gl'}); r.close(); return false;}
      catch {return true;}
    },asset);
    assert.ok(denied,'Invalid asset must reject: '+asset);
    await page.unroute('**/assets/'+asset);
  }
  const noGL=await page.evaluate(async()=>{
    const {createRenderer}=await import('/render.mjs');
    const canvas=document.createElement('canvas');
    canvas.getContext=()=>null;
    try {const r=await createRenderer(canvas,{renderer:'gl'}); r.close(); return false;}
    catch {return true;}
  });
  assert.ok(noGL,'Unavailable WebGL must reject');
  assert.deepEqual(errors,[]);
} finally {await browser?.close(); await new Promise(r=>server.close(r));}
