// Browser-only regression driver. Application behavior lives in Memobits.
const { chromium } = require('playwright');
const assert = require('node:assert/strict');
(async () => {
  const browser = await chromium.launch({ headless: true, args: ['--disable-background-networking'] });
  try {
    const page = await browser.newPage({ viewport: { width: 1280, height: 900 } });
    const origin = process.argv[2];
    await page.route('**/*', route => {
      if (new URL(route.request().url()).origin === origin) return route.continue();
      return route.abort();
    });
    const errors = [];
    page.on('pageerror', error => errors.push(error.message));
    await page.goto(origin, { waitUntil: 'networkidle' });
    assert.equal(await page.title(), 'Event catalog · Fieldnotes');
    assert.equal(await page.locator('.card').count(), 4);
    assert.equal(await page.locator('header').evaluate(el => getComputedStyle(el).backgroundColor), 'rgb(22, 62, 67)');
    if (process.argv[3]) await page.screenshot({ path: process.argv[3], fullPage: true });
    await page.getByLabel('Category').selectOption('Music');
    await page.getByRole('button', { name: 'Find events' }).click();
    assert.equal(await page.locator('.card').count(), 1);
    assert.equal(await page.getByLabel('Category').inputValue(), 'Music');
    await page.getByRole('link', { name: 'View event' }).click();
    await page.getByLabel('Event title').fill('Garden <script>alert(1)</script>');
    await page.getByLabel('Description').fill('A quiet evening & shared songs.');
    await page.getByRole('button', { name: 'Save changes' }).click();
    assert.equal(await page.getByRole('heading', { name: 'Changes saved' }).count(), 1);
    await page.getByRole('link', { name: 'Event calendar' }).click();
    assert.equal(await page.getByText('Garden <script>alert(1)</script>', { exact: true }).count(), 1);
    assert.equal(await page.locator('script').count(), 0);
    await page.setViewportSize({ width: 390, height: 844 });
    assert.equal(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth), true);
    assert.deepEqual(errors, []);
  } finally {
    await browser.close();
  }
})().catch(error => { console.error(error); process.exitCode = 1; });
