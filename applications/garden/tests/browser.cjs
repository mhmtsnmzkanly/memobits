// Observe frames in the test page and drive real keyboard input.
const {chromium} = require('playwright');
const assert = require('node:assert/strict');
(async () => {
  const browser = await chromium.launch({headless:true,args:['--no-sandbox','--enable-unsafe-swiftshader']});
  try {
    const page = await browser.newPage({viewport:{width:1200,height:900}});
    await page.route('**/boot.mjs', async route => {
      const response = await route.fetch();
      const body = (await response.text()).replace('function acceptFrame(frame) {',
        'function acceptFrame(frame) { window.testFrame = Array.from(frame);');
      await route.fulfill({response, body});
    });
    await page.goto(process.env.BASE_URL || 'http://127.0.0.1:8080');
    await page.waitForFunction(() => +document.body.dataset.draws > 0);
    await page.keyboard.press('Enter');
    await page.waitForFunction(() => window.testFrame?.[1] === 1);
    const held = new Set();
    async function hold(key, on) {
      if (on && !held.has(key)) { await page.keyboard.down(key); held.add(key); }
      if (!on && held.has(key)) { await page.keyboard.up(key); held.delete(key); }
    }
    async function waypoint(x,z,jump=false) {
      let jumped = false, lastTick = -1;
      const deadline = Date.now()+60000;
      while (Date.now()<deadline) {
        const f = await page.evaluate(() => window.testFrame);
        if (f[1] === 2) break;
        assert.equal(f[1],1);
        if (f[2] === lastTick) { await page.waitForTimeout(8); continue; }
        lastTick = f[2];
        const dx=x-(f[12]|0), dz=z-(f[14]|0);
        if (Math.abs(dx)<=100 && Math.abs(dz)<=100) break;
        await hold('ArrowLeft',dx < -100);
        await hold('ArrowRight',dx > 100);
        await hold('ArrowUp',dz < -100);
        await hold('ArrowDown',dz > 100);
        if (jump && !jumped && (f[12]|0)>=-2200) {
          await page.keyboard.press('Space'); jumped=true;
        }
        if (Math.abs(dx)<1200 && Math.abs(dz)<1200) await page.keyboard.press('e');
      }
      assert.ok(Date.now()<deadline,'Waypoint timed out');
      for (const key of [...held]) await hold(key,false);
      await page.keyboard.press('e');
    }
    for (const [x,z,jump] of [[-8000,0],[-4000,1800],[-3000,-1600],
      [0,-1600,true],[4000,1600],[8000,0],[10600,0]]) await waypoint(x,z,jump);
    const result = await page.evaluate(() => window.testFrame);
    assert.equal(result[1],2);
    assert.equal(result[3],5);
    await page.locator('#save').click();
    await page.locator('#restart').click();
    await page.waitForFunction(() => window.testFrame?.[1] === 1);
    await page.locator('#load').click();
    await page.waitForFunction(() => window.testFrame?.[1] === 2);
    console.log('Chromium orchard victory, save, restart and restore passed');
  } finally { await browser.close(); }
})().catch(e => { console.error(e); process.exitCode=1; });
