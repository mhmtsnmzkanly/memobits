// Run against the locally built site. The route varies only the survey seed.
const { chromium } = require('playwright');
const assert = require('node:assert/strict');
(async () => {
  const browser = await chromium.launch({headless: true, args: ['--no-sandbox']});
  try {
    for (const [name, seed] of [['small', 1073741867], ['medium', 2147483691], ['large', 43]]) {
      const page = await browser.newPage({viewport: {width: 1200, height: 900}});
      const errors = [];
      page.on('pageerror', error => errors.push(error.message));
      await page.route('**/game.json', async route => {
        const response = await route.fetch();
        const config = await response.json();
        config.seed = seed;
        await route.fulfill({response, json: config});
      });
      await page.goto(process.argv[2] || 'http://127.0.0.1:8080');
      await page.waitForFunction(() => +document.body.dataset.draws > 0);
      await page.keyboard.press('Enter');
      await page.waitForFunction(() => document.body.dataset.stage === '1');
      await page.keyboard.press('b');
      await page.waitForFunction(() => +document.body.dataset.score >= 1);
      const before = await page.locator('body').evaluate(e => ({...e.dataset}));
      await page.waitForTimeout(2000);
      const after = await page.locator('body').evaluate(e => ({...e.dataset}));
      assert.ok(+after.tick > +before.tick);
      assert.ok(+after.items <= 256);
      await page.click('#pause');
      const tick = await page.locator('body').getAttribute('data-tick');
      await page.waitForTimeout(200);
      assert.equal(await page.locator('body').getAttribute('data-tick'), tick);
      await page.click('#save');
      await page.waitForFunction(() => document.querySelector('#notice').textContent.includes('Saved on'));
      await page.click('#restart');
      await page.waitForFunction(() => document.body.dataset.score === '0');
      await page.click('#load');
      await page.waitForFunction(() => document.querySelector('#notice').textContent.includes('reopened'));
      assert.ok(+await page.locator('body').getAttribute('data-score') >= 1);
      if (name === 'large' && process.env.COLONY_SCREENSHOT) {
        await page.screenshot({path: process.env.COLONY_SCREENSHOT});
      }
      assert.deepEqual(errors, []);
      console.log(JSON.stringify({name, seed, before, after}));
      await page.close();
    }
  } finally { await browser.close(); }
})().catch(error => {console.error(error); process.exitCode = 1;});
