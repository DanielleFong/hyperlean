/* Run with Playwright Chromium installed and the site served at BASE. */
import { chromium } from 'playwright'
import assert from 'node:assert/strict'
const base = process.env.BASE || 'http://127.0.0.1:8977'
const browser = await chromium.launch({
  channel: 'chromium',
  args: ['--enable-unsafe-swiftshader'],
})
try {
  const page = await browser.newPage({
    reducedMotion: 'reduce',
    permissions: ['clipboard-read', 'clipboard-write'],
  })
  const errors = []
  page.on('pageerror', (e) => errors.push(e.message))
  page.on('response', (r) => {
    if (r.status() >= 400) errors.push([r.status(), r.url()])
  })
  const fits = async () => {
    const [w, avail] = await page.evaluate(() => [
      document.documentElement.scrollWidth,
      window.innerWidth,
    ])
    assert.equal(w, avail)
  }
  await page.goto(base)
  await page.evaluate(() => document.fonts.ready)
  await page.locator('#headline').filter({ hasText: '29.7' }).waitFor()
  for (const width of [
    320, 375, 390, 430, 740, 750, 768, 820, 900, 1024, 1280, 1440, 1920,
  ]) {
    await page.setViewportSize({ width, height: 900 })
    await fits()
    assert(
      await page
        .locator('h1 em')
        .evaluate((el) => el.getBoundingClientRect().right < innerWidth),
    )
  }
  await page.setViewportSize({ width: 390, height: 844 })
  await page.click('#menu')
  await page.click('nav a[href="#downloads"]')
  await fits()
  for (const id of [
    'macos-arm64',
    'linux-x86_64',
    'linux-arm64',
    'macos-x86_64',
  ]) {
    await page.click('[data-os="' + id + '"]')
    assert((await page.textContent('#commands')).includes(id))
  }
  await page.click('#copy')
  await page.waitForFunction(
    () => document.querySelector('#copy').textContent !== 'Copy',
  )
  await page.click('button[data-case="openai"]')
  assert.match(await page.textContent('#headline'), /22.7/)
  await page.click('button[data-case="alpoge"]')
  assert.match(await page.textContent('#headline'), /16.8/)
  await page.click('button[data-case="anthropic"]')
  assert.match(await page.textContent('#headline'), /29.7/)
  assert.match(await page.textContent('#bars'), /1932.31 s/)
  assert.match(await page.textContent('#note'), /Checking the declarations/)
  await page.click('#detailsBtn')
  assert.equal(await page.locator('#samples tbody tr').count(), 2)
  await page.click('#detailsBtn')
  await page.click('button[data-metric="time"]')
  assert.match(await page.textContent('#bars'), /slean PGO/)
  assert.equal(await page.locator('.barrow').count(), 4)
  assert.match(await page.textContent('#headline'), /65.17/)
  await page.click('button[data-metric="ram"]')
  assert.match(await page.textContent('#headline'), /4.17/)
  await page.click('#detailsBtn')
  assert.equal(await page.locator('#samples tbody tr').count(), 4)
  assert(
    (await page.locator('#samples a').first().getAttribute('href')).endsWith(
      'anthropic-solution.ndjson.zst',
    ),
  )
  assert.match(await page.textContent('#experiment'), /100\.9M/)
  for (const key of ['fork', 'join'])
    await page.click('[data-path="' + key + '"]')
  for (const key of [
    'window',
    'device',
    'native',
    'fragments',
    'cache',
    'order',
  ])
    await page.click('[data-exp="' + key + '"]')
  await page.click('details:nth-child(2) summary')
  await fits()
  await page.goto(base + '/methods/')
  assert.equal(await page.locator('.method').count(), 32)
  for (const group of ['Limits', 'Sharing', 'Replay', 'Search']) {
    await page.click('[data-group="' + group + '"]')
    assert.equal(await page.locator('.method:visible').count(), 8)
    await page.locator('.method:visible summary').first().click()
    await fits()
  }
  await page.goto(base + '/compare/')
  assert.match(await page.title(), /benchmarks/i)
  await page.click('[data-action="tab"][data-key="module"]')
  await fits()
  await page.goto(base + '/traces/')
  await page.click('#next')
  await fits()
  await page.goto(base + '/lab/')
  await page.click('#wasm')
  await page.waitForSelector('#rows tr')
  await fits()
  assert.match(await page.textContent('#status'), /1,203 scripts matched/)
  if (
    await page.evaluate(async () =>
      Boolean(await navigator.gpu?.requestAdapter()),
    )
  ) {
    await page.click('#gpu')
    await page.waitForFunction(() => !document.querySelector('#gpu').disabled)
    assert.match(await page.textContent('#status'), /1,203 scripts matched/)
  }
  await page.goto(base)
  if (await page.locator('#play').isVisible()) {
    await page.click('#play')
    await page.click('#reset')
    await page.click('#play')
  }
  assert.deepEqual(errors, [])
  console.log(
    'Responsive layouts, benchmark controls, downloads, methods, WASM and supported device checks passed.',
  )
} finally {
  await browser.close()
}
