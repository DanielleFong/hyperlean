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
  chosen = 'anthropic',
  metric = 'progress'
const titles = {
  openai: 'OpenAI four-sphere',
  anthropic: 'Anthropic four-sphere',
  alpoge: 'Alpöge ABC',
}
function chart() {
  if (!cases) return
  const data = cases[chosen],
    progress = metric === 'progress',
    isTime = metric !== 'ram'
  const rows = ['HyperLean', 'slean', 'slean PGO', 'nano-lean'].map((label) => {
    const hits = data.rows.filter((r) => r.label === label && r.exit === 0)
    const raw = hits.map((h) => h[isTime ? 'wallNs' : 'peakRSS'] / 1e9)
    const value = (raw[0] + raw[1]) / 2
    return { label, raw, value }
  })
  const main = rows[0]
  const plot = progress
    ? [
        { label: 'HyperLean · 14', value: main.value },
        { label: 'Stock Lean · 1', value: data.stockWall },
      ]
    : rows
  const max = Math.max(...plot.map((r) => r.value))
  const measure = isTime ? ' s' : ' GB'
  $('#workload').textContent = format(data.declarations) + ' declarations'
  $('#project').textContent = titles[chosen]
  $('#headline').innerHTML = progress
    ? (data.stockWall / main.value).toFixed(1) + '<em>×</em>'
    : main.value.toFixed(2) + '<em>' + measure + '</em>'
  $('#delta').textContent = progress
    ? 'HyperLean vs one-thread stock Lean'
    : isTime
      ? 'HyperLean median wall time'
      : 'HyperLean median peak memory'
  $('#scheme').textContent = progress ? 'Workers · 14 vs 1' : '14 workers each'
  $('#units').textContent = (isTime ? 'Seconds' : 'GB') + ' · lower is better'
  $('#bars').innerHTML = plot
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
  const runs = data.rows
    .filter((r) => r.label === 'HyperLean')
    .map((r) => JSON.parse(r.message))
  const stage = (key) => ((runs[0][key] + runs[1][key]) / 2e9).toFixed(2)
  $('#versus').textContent = progress
    ? 'Time saved per replay · ' +
      (data.stockWall - main.value).toFixed(1) +
      ' s'
    : 'Same export · Fresh process · Two runs each'
  const best = rows.reduce((a, b) => (a.value < b.value ? a : b))
  if (progress) {
    $('#note').textContent =
      'Inside HyperLean, reading and indexing took ' +
      stage('parseIndexNs') +
      ' s. Checking the declarations took ' +
      stage('verifyNs') +
      ' s. The bars include startup and shutdown.'
  } else if (isTime) {
    $('#note').textContent =
      'The next target for a fresh check is ' +
      best.value.toFixed(2) +
      ' s, measured here with ' +
      best.label +
      '. All checkers started without a saved verdict.'
  } else {
    $('#note').textContent =
      'HyperLean had the lowest median peak RSS in this comparison.'
  }
  const original = sources[chosen]
  $('#samples').innerHTML =
    '<table><thead><tr><th>Checker</th><th>First</th><th>Second</th></tr></thead><tbody>' +
    (progress
      ? [main, { label: 'Stock Lean · 1', raw: [data.stockWall] }]
      : rows
    )
      .map(
        (r) =>
          '<tr><th>' +
          r.label +
          '</th><td>' +
          r.raw[0].toFixed(3) +
          measure +
          '</td><td>' +
          (r.raw.length === 2 ? r.raw[1].toFixed(3) + measure : '—') +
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
  intern: {
    value: '100.9M',
    caption: 'Cross-theorem matches · three full exports',
    title: 'How often does a term come back?',
    text: 'We gave expressions 32-bit IDs in Lean and walked each file once. Across 370,527 theorems, 35.5% of the terms we visited had appeared in an earlier theorem in the same file. Lean checked that a shared ID names the same expression. Before we can reuse a computed type, we also have to establish that the context matches.',
    link: repo + '/tree/main/experiments/fragment#one-pass-through-a-file',
    action: 'Inspect the expression census',
  },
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
  fragments: {
    value: '3,968',
    caption: 'Repeated fragment checks avoided',
    title: 'Let agents find a shared path.',
    text: 'In a synthetic test, 32 agents each sent the same 128 small lemmas followed by a different proof. The experimental tree checked the shared path once and all 32 final proposals. It refused both deliberate errors. Replaying every path took 96.6 ms per batch, the tree took 3.45 ms, and keeping the parent handle took 2.06 ms.',
    link: repo + '/tree/main/experiments/fragment#shared-paths',
    action: 'Inspect all six trial orders',
  },
  native: {
    value: '722,754',
    caption: 'Fragment lookups · three proof slices',
    title: 'Follow a lookup to the silicon.',
    text: 'We recorded the keys a substitution walk actually visited. Handwritten ARM64, Metal and CUDA found the same slots. On the OpenAI slice the RTX PRO 6000 took 30–31 µs with data resident and 164–170 µs through readback. Upload alone took 1.61–1.79 ms. In full replays the inline ARM64 scan slowed OpenAI and ABC. Only Lean checks the proposed match.',
    link: repo + '/tree/main/experiments/fragment',
    action: 'Read the code and timings',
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
experiment('intern')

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
