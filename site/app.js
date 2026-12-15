const $ = (s) => document.querySelector(s)
const $$ = (s) => Array.from(document.querySelectorAll(s))
const format = (n) => n.toLocaleString('en-US')
const arrow = '<svg aria-hidden="true"><use href="#go"/></svg>'
const repo = 'https://github.com/DanielleFong/hyperlean'
const release = repo + '/releases/download/v0.1.0/'
function select(selector, key, value) {
  for (const b of $$(selector))
    b.setAttribute('aria-pressed', b.dataset[key] === value)
}
$('#menu').onclick = (e) => {
  const isOpen = $('#navlinks').classList.toggle('open')
  $('#menu').setAttribute('aria-expanded', isOpen)
}
function closeNav() {
  $('#navlinks').classList.remove('open')
  $('#menu').setAttribute('aria-expanded', false)
}
$$('nav a').forEach((a) => (a.onclick = closeNav))
document.addEventListener('keydown', (e) => {
  if (e.key === 'Escape') closeNav()
})

let sources,
  cases,
  chosen = 'openai',
  metric = 'time'
const titles = {
  openai: 'OpenAI four-sphere',
  anthropic: 'Anthropic four-sphere',
  alpoge: 'Alpöge ABC',
}
function chart() {
  if (!cases) return
  const data = cases[chosen],
    isTime = metric === 'time'
  const rows = ['HyperLean', 'slean', 'slean PGO', 'nano-lean'].map((label) => {
    const hits = data.rows.filter((r) => r.label === label && r.exit === 0)
    const raw = hits.map((h) => h[isTime ? 'wallNs' : 'peakRSS'] / 1e9)
    const value = (raw[0] + raw[1]) / 2
    return { label, raw, value }
  })
  const main = rows[0],
    best = rows.reduce((a, b) => (a.value < b.value ? a : b))
  const max = Math.max(...rows.map((r) => r.value))
  const measure = isTime ? ' s' : ' GB'
  $('#workload').textContent = format(data.declarations) + ' declarations'
  $('#project').textContent = titles[chosen]
  $('#headline').innerHTML = isTime
    ? (data.stockWall / main.value).toFixed(1) + '<em>×</em>'
    : main.value.toFixed(2) + '<em> GB</em>'
  $('#delta').textContent = isTime
    ? 'HyperLean vs stock Lean'
    : 'HyperLean median peak memory'
  $('#units').textContent = (isTime ? 'Seconds' : 'GB') + ' · lower is better'
  $('#bars').innerHTML = rows
    .map(
      (r) =>
        '<div class="barrow"><span>' +
        r.label +
        '</span><div class="rail"><div style="width:' +
        (100 * r.value) / max +
        '%"></div></div><strong>' +
        r.value.toFixed(2) +
        measure +
        '</strong></div>',
    )
    .join('')
  $('#versus').textContent =
    'Stock Lean · 1 thread · ' + format(data.stockWall) + ' s'
  $('#note').textContent = isTime
    ? chosen === 'anthropic'
      ? 'Nano-Lean and slean were within 0.04 s of each other.'
      : best.label + ' was fastest in this comparison.'
    : 'HyperLean had the lowest median peak RSS in this comparison.'
  const original = sources[chosen]
  $('#samples').innerHTML =
    '<table><thead><tr><th>Checker</th><th>First</th><th>Second</th></tr></thead><tbody>' +
    rows
      .map(
        (r) =>
          '<tr><th>' +
          r.label +
          '</th><td>' +
          r.raw[0].toFixed(3) +
          measure +
          '</td><td>' +
          r.raw[1].toFixed(3) +
          measure +
          '</td></tr>',
      )
      .join('') +
    '</tbody></table><p>Input · ' +
    (data.bytes / 1e9).toFixed(3) +
    ' GB · SHA-256</p><code>' +
    data.sha256 +
    '</code><div class="actions raw"><a class="textlink" href="' +
    original +
    '">Original export (.zst) ' +
    arrow +
    '</a><a class="textlink" href="' +
    repo +
    '/blob/main/scripts/replay.py">Reproduce this run ' +
    arrow +
    '</a></div>'
}
$$('[data-case]').forEach(
  (el) =>
    (el.onclick = () => {
      chosen = el.dataset.case
      select('button[data-case]', 'case', chosen)
      chart()
    }),
)
$$('[data-metric]').forEach(
  (el) =>
    (el.onclick = () => {
      metric = el.dataset.metric
      select('[data-metric]', 'metric', metric)
      chart()
    }),
)
$('#detailsBtn').onclick = () => {
  const open = $('#samples').hidden
  $('#samples').hidden = !open
  $('#detailsBtn').setAttribute('aria-expanded', open)
  $('#detailsBtn').innerHTML = open
    ? 'Hide samples <span>−</span>'
    : 'View samples <span>+</span>'
}
Promise.all(
  ['/data/matched.json', '/data/sources.json'].map((url) =>
    fetch(url).then((r) => r.json()),
  ),
)
  .then(([d, urls]) => {
    sources = urls
    cases = d.cases
    chart()
  })
  .catch(() => {
    $('#bars').innerHTML =
      '<a href="/compare/" class="under">Open the embedded benchmark records</a>'
  })

function drawGraph(mode) {
  const single = mode === 'join'
  const lines = [],
    nodes = []
  for (let i = 0; i < 32; i++) {
    const x = 28 + (484 * i) / 31,
      end = single ? 270 : 68 + (404 * (i % 8)) / 7
    const c = single ? '#92c5ce' : i % 2 ? '#7adcf8' : '#6df5c6'
    lines.push(
      '<path d="M' +
        x +
        ' 56 C' +
        x +
        ' 122 ' +
        end +
        ' 92 ' +
        end +
        ' 152" stroke="' +
        c +
        '" opacity=".44"/>',
    )
    nodes.push('<circle cx="' + x + '" cy="52" r="2.9" fill="' + c + '"/>')
  }
  for (let i = 0; i < (single ? 1 : 8); i++) {
    const x = single ? 270 : 68 + (404 * i) / 7
    lines.push(
      '<path d="M' +
        x +
        ' 152 C' +
        x +
        ' 230 270 190 270 236" stroke="#79978c" opacity=".78"/>',
    )
    nodes.push(
      '<circle cx="' +
        x +
        '" cy="152" r="12" fill="#0a131a" stroke="#d2fa59"/><path d="M' +
        (x - 5) +
        ' 152l3.5 4 7-8" stroke="#d2fa59" stroke-width="2"/>',
    )
  }
  $('#flow').innerHTML =
    '<g fill="none" stroke-width="1">' +
    lines.join('') +
    '</g>' +
    nodes.join('') +
    '<rect x="190" y="229" width="160" height="39" rx="7" fill="#182725" stroke="#5e8179"/><text x="270" y="254" fill="#dbeee5" text-anchor="middle">VERIFIED BASE</text><text x="270" y="29" fill="#9cb0bd" text-anchor="middle">AGENT REQUESTS</text>'
  $('#flowtext').textContent = single
    ? '32 concurrent requests for the same bytes on the same handle shared one check in our test.'
    : 'Distinct proofs require distinct checks. The diagram groups them by lane. No proof result carries over to the next request.'
}
$$('[data-path]').forEach(
  (b) =>
    (b.onclick = () => {
      select('[data-path]', 'path', b.dataset.path)
      drawGraph(b.dataset.path)
    }),
)
drawGraph('join')

const experiments = {
  order: {
    value: '1.67%',
    caption: 'Allocation ticks saved on validation',
    title: 'Learn when to unfold.',
    text: 'We observed the first 64 conversion calls and tested four reduction orders on the same terms. Out of 100 candidate policies, the six-rule model saved 1.67% on 218 validation examples. On expensive unseen OpenAI terms it spent 4.94% more. Stock order stayed the default.',
    link: '/traces/',
    action: 'Run the trace player',
  },
  window: {
    value: '11.56 s',
    caption: 'Anthropic · median process time',
    title: 'Move the long jobs forward.',
    text: 'We grouped adjacent declarations by historical check cost and scheduled heavy groups first in a Nano-Lean fork. Median time fell from 13.30 to 11.56 seconds on Anthropic. OpenAI and ABC slowed down. Peak memory fell on all three.',
    link: '/data/nano.json',
    action: 'Inspect the schedule audit',
  },
  cache: {
    value: '21.3×',
    caption: 'Batch speedup including candidate generation',
    title: 'Make the working set fit.',
    text: 'Doubling the slean worker’s session capacity kept a shared chamber computation in memory. We checked 1,024 competing proof candidates, with two invalid expressions. Four paired tests matched the Lean batch verdicts. This gain applies to that highly repetitive workload.',
    link: '/data/swarm.json',
    action: 'Inspect the paired trials',
  },
  device: {
    value: '1,203',
    caption: 'Substitutions matched by Lean',
    title: 'Let the device propose.',
    text: 'WASM and WebGPU proposed the same edits under binders. On four slices, WASM took 1.5–1.6 ms in total and GPU readback brought WebGPU to 9.1–9.9 ms. Another 167 sites needed a fallback. The device has no authority to admit a proof.',
    link: '/lab/',
    action: 'Run the browser lab',
  },
}
function experiment(key) {
  select('[data-exp]', 'exp', key)
  const x = experiments[key]
  $('#experiment').innerHTML =
    '<div class="bigstat">' +
    x.value +
    '</div><div class="eyebrow">' +
    x.caption +
    '</div><h3>' +
    x.title +
    '</h3><p>' +
    x.text +
    '</p><a class="textlink" href="' +
    x.link +
    '">' +
    x.action +
    arrow +
    '</a>'
}
$$('[data-exp]').forEach((b) => (b.onclick = () => experiment(b.dataset.exp)))
experiment('order')

const platforms = [
  ['macos-arm64', 'macOS', 'Apple Silicon', 'Native · M4 Max', '68.4 MB'],
  ['macos-x86_64', 'macOS', 'Intel', 'Tested via Rosetta', '76.9 MB'],
  [
    'linux-x86_64',
    'Linux',
    'x86-64',
    'Native · Ubuntu 24.04 on WSL',
    '78.4 MB',
  ],
  ['linux-arm64', 'Linux', 'ARM64', 'Tested via QEMU', '70.7 MB'],
]
$('#downloads-list').innerHTML = platforms
  .map(
    ([id, name, cpu, test, size]) =>
      '<div class="platform"><button data-os="' +
      id +
      '" aria-pressed="false"><span class="radio"></span><span>' +
      name +
      ' <strong>' +
      cpu +
      '</strong><small>' +
      test +
      '</small></span></button><a download href="' +
      release +
      'hyperlean-' +
      id +
      '.tar.gz" aria-label="Download ' +
      name +
      ' ' +
      cpu +
      '">' +
      size +
      ' <svg><use href="#down"/></svg></a></div>',
  )
  .join('')

function target(i) {
  const [id, name, cpu] = platforms[i],
    base = 'hyperlean-' + id
  select('[data-os]', 'os', id)
  $('#osname').textContent = name + ' · ' + cpu
  const tool = name === 'macOS' ? 'shasum -a 256' : 'sha256sum'
  $('#commands').textContent = [
    'url=' + release,
    'pkg=' + base,
    'curl -fLO "${url}${pkg}.tar.gz" &&',
    'curl -fsSL "${url}SHA256SUMS" | grep "  ${pkg}.tar.gz$" | ' +
      tool +
      ' -c - &&',
    'tar -xzf "${pkg}.tar.gz" &&',
    'cd "$pkg" &&',
    'python3 scripts/smoke.py',
  ].join('\n')
  $('#copy').textContent = 'Copy'
}
$$('[data-os]').forEach((b, i) => (b.onclick = () => target(i)))
target(navigator.platform.includes('Linux') ? 2 : 0)
$('#copy').onclick = async () => {
  try {
    await navigator.clipboard.writeText($('#commands').textContent)
    $('#copy').textContent = 'Copied ✓'
  } catch {
    const r = document.createRange()
    r.selectNodeContents($('#commands'))
    getSelection().removeAllRanges()
    getSelection().addRange(r)
    $('#copy').textContent = 'Selected'
  }
  setTimeout(() => {
    $('#copy').textContent = 'Copy'
  }, 1800)
}
