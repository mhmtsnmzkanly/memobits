// Drive a complete run using only keyboard input and observed frame packets.
const {chromium} = require('playwright');
const assert = require('node:assert/strict');
(async () => {
  const browser = await chromium.launch({headless:true,args:['--no-sandbox']});
  try {
    const page = await browser.newPage({viewport:{width:1200,height:900}});
    await page.route('**/boot.mjs', async route => {
      const response = await route.fetch();
      const body = (await response.text()).replace('function acceptFrame(frame) {',
        'function acceptFrame(frame) { window.testFrame = Array.from(frame);');
      await route.fulfill({response,body});
    });
    await page.goto(process.argv[2] || 'http://127.0.0.1:8080');
    await page.waitForFunction(() => window.testFrame?.[1] === 0);
    await page.keyboard.press('Enter');
    await page.waitForFunction(() => window.testFrame?.[1] === 1);
    const skipped = new Set();
    for (let turn=0;turn<160;turn++) {
      const f = await page.evaluate(() => window.testFrame);
      if (f[1] === 2) break;
      assert.equal(f[1],1);
      const x = Math.round((f[12]|0)/2000), z = Math.round((f[14]|0)/2000);
      const objects = new Map();
      for(let i=16;i<f.length;i+=10) {
        const id=f[i];
        if ([3,5,10,13].includes(id)) {
          const key=[Math.round((f[i+1]|0)/2000),Math.round((f[i+3]|0)/2000)].join(',');
          objects.set(key,id);
        }
      }
      const r = f[3]>=8 ? 10 : f[3]>=4 ? 7 : 4;
      const queue = [[x,z,null]], visited = new Set([x+','+z]);
      let move = null;
      for(let q=0;q<queue.length && move===null;q++) {
        const [a,b,first]=queue[q], key=a+','+b;
        if(first && !objects.has(key) && !skipped.has(key)) {move=first;break;}
        for(const [dx,dz,k] of [[-1,0,'ArrowLeft'],[1,0,'ArrowRight'],[0,-1,'ArrowUp'],[0,1,'ArrowDown']]) {
          const nx=a+dx,nz=b+dz,n=nx+','+nz;
          if(Math.abs(nx)>r || Math.abs(nz)>r || visited.has(n) || [5,10,13].includes(objects.get(n))) continue;
          visited.add(n); queue.push([nx,nz,first || k]);
        }
      }
      if (!move) throw Error('No visible building site');
      await page.keyboard.down(move);
      await page.waitForFunction(([a,b]) => {
        const f=window.testFrame;
        return Math.round((f[12]|0)/2000)!==a || Math.round((f[14]|0)/2000)!==b;
      },[x,z],{timeout:10000});
      await page.keyboard.up(move);
      // Build only after arriving on a clear cell. A crew may temporarily
      // occupy it, in which case the simulation rejects the request.
      const g=await page.evaluate(() => window.testFrame);
      const gx=Math.round((g[12]|0)/2000), gz=Math.round((g[14]|0)/2000);
      let blocked=false;
      for(let i=16;i<g.length;i+=10) if([3,5,10,13].includes(g[i]) &&
        Math.round((g[i+1]|0)/2000)===gx && Math.round((g[i+3]|0)/2000)===gz) blocked=true;
      if(!blocked && g[6]>=7) {
        await page.keyboard.press('b');
        await page.waitForTimeout(180);
        const next=await page.evaluate(() => window.testFrame);
        if(next[3]===g[3]) skipped.add(gx+','+gz);
      }
    }
    const result=await page.evaluate(() => window.testFrame);
    assert.equal(result[1],2);
    assert.equal(result[3],12);
    console.log('Chromium colony victory: 12 cottages at tick '+result[2]);
  } finally { await browser.close(); }
})().catch(e=>{console.error(e);process.exitCode=1;});
