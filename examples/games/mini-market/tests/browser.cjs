// Drive the real playhouse using the documented harvest route.
const {chromium}=require('playwright');
const assert=require('node:assert/strict');
const url=new URL(process.argv[2] || process.env.BASE_URL || 'http://127.0.0.1:8080');
if (!['127.0.0.1','localhost','[::1]'].includes(url.hostname)) throw Error('Use a loopback URL');
(async()=>{
  const browser=await chromium.launch({headless:true,args:['--no-sandbox']});
  try {
    const page=await browser.newPage({viewport:{width:1360,height:900}});
    const errors=[];
    page.on('pageerror',e=>errors.push(String(e)));
    await page.goto(url.href);
    await page.waitForFunction(()=>+document.body.dataset.draws>0);
    await page.keyboard.press('Enter');
    await page.waitForFunction(()=>document.body.dataset.stage==='1');
    async function move(key,n) {
      const tick=+(await page.locator('body').getAttribute('data-tick'));
      await page.keyboard.down(key);
      try {
        await page.waitForFunction(t=>+document.body.dataset.tick>=t,tick+n,{polling:10,timeout:15000});
      } finally {await page.keyboard.up(key);}
    }
    async function gather(n) {
      await page.keyboard.press('e');
      await page.waitForFunction(n=>+document.body.dataset.carried===n,n,{timeout:10000});
    }
    await move('ArrowUp',20); await gather(1);
    await move('ArrowRight',20); await gather(2);
    await move('ArrowDown',20); await gather(3);
    await move('ArrowLeft',20); await move('ArrowDown',24);
    await page.keyboard.press('b');
    await page.waitForFunction(()=>document.body.dataset.score==='10',null,{timeout:10000});
    await page.keyboard.press('e');
    await page.waitForFunction(()=>document.body.dataset.stage==='2',null,{timeout:10000});
    assert.equal(await page.locator('body').getAttribute('data-score'),'40');
    await page.click('#save');
    await page.waitForFunction(()=>document.querySelector('#notice').textContent.includes('Saved on'));
    await page.click('#restart');
    await page.waitForFunction(()=>document.body.dataset.stage==='1');
    await page.click('#load');
    await page.waitForFunction(()=>document.body.dataset.stage==='2');
    assert.deepEqual(errors,[]);
    console.log('Chromium market victory, save, restart and restore passed');
  } finally {await browser.close();}
})().catch(e=>{console.error(e);process.exitCode=1;});
