// Run against the loopback board with Playwright available on NODE_PATH.
const { chromium } = require('playwright');
(async () => {
  const browser = await chromium.launch({headless:true, args:['--no-sandbox']});
  try {
    const a = await browser.newContext();
    const b = await browser.newContext();
    const p = await a.newPage(), q = await b.newPage();
    const url = 'http://127.0.0.1:' + process.argv[2];
    await Promise.all([p.goto(url), q.goto(url)]);
    await Promise.all([p.locator('.card').first().waitFor(), q.locator('.card').first().waitFor()]);
    await p.locator('.card').filter({hasText:'Prepare handoff'}).getByRole('button').click();
    await q.locator('article').filter({has: q.getByRole('heading',{name:'Doing',exact:true})})
      .getByText('Prepare handoff').waitFor({timeout:15000});
    await b.setOffline(true);
    await p.locator('.card').filter({hasText:'Prepare handoff'}).getByRole('button').click();
    await b.setOffline(false);
    await q.locator('article').filter({has:q.getByRole('heading',{name:'Done',exact:true})})
      .getByText('Prepare handoff').waitFor({timeout:20000});
    console.log('Chromium two-client live updates and reconnect passed');
  } finally { await browser.close(); }
})().catch(e => { console.error(e); process.exitCode=1; });
