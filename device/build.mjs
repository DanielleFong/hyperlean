import { createHash } from 'node:crypto'
import { execFileSync } from 'node:child_process'
import { readFileSync, writeFileSync, mkdirSync } from 'node:fs'
import { gzipSync } from 'node:zlib'
import assert from 'node:assert/strict'

mkdirSync('.build', { recursive: true })
const sha = (data) => createHash('sha256').update(data).digest('hex')
const pins = JSON.parse(readFileSync('./inputs.json'))
const files = []
for (const [name, pin] of Object.entries(pins)) {
  const input = readFileSync(
    process.argv[2] + '/' + name + '.ndjson',
  )
  assert.equal(sha(input), pin.sha256)
  const dag = []
  const roots = []
  const range = (i) => dag[i * 5 + 4]
  const descend = (i) => Math.max(0, range(i) - 1)
  for (const line of input.toString().trimEnd().split('\n')) {
    const e = JSON.parse(line)
    if (e.ie === undefined) continue
    assert.equal(e.ie, dag.length / 5)
    if (e.bvar !== undefined) dag.push(1, e.bvar, 0, 0, e.bvar + 1)
    else if (e.app) {
      const { fn, arg } = e.app
      if (dag[5 * fn] === 3) roots.push(e.ie)
      dag.push(2, fn, arg, 0, Math.max(range(fn), range(arg)))
    } else if (e.lam || e.forallE) {
      const { type, body } = e.lam ?? e.forallE
      dag.push(
        e.lam ? 3 : 4,
        type,
        body,
        0,
        Math.max(range(type), descend(body)),
      )
    } else if (e.letE) {
      const { type, value, body } = e.letE
      roots.push(e.ie)
      dag.push(
        5,
        type,
        body,
        value,
        Math.max(range(type), range(value), descend(body)),
      )
    } else if (e.proj) {
      const x = e.proj.struct
      dag.push(6, x, 0, 0, range(x))
    } else {
      assert(['const', 'sort', 'natVal', 'strVal'].some((k) => k in e))
      dag.push(0, 0, 0, 0, 0)
    }
  }
  const binary = Buffer.from(new Uint32Array(dag.concat(roots)).buffer)
  files.push({
    name,
    nodes: dag.length / 5,
    count: roots.length,
    source: pin.sha256,
    hash: sha(binary),
    packed: gzipSync(binary).toString('base64'),
  })
}
execFileSync('rustc', [
  '--target',
  'wasm32-unknown-unknown',
  '--crate-type',
  'cdylib',
  '-C',
  'strip=symbols',
  '-O',
  'proposal.rs',
  '-o',
  '.build/proposal.wasm',
])
const wasm = readFileSync('.build/proposal.wasm')
const shader = readFileSync('proposal.wgsl', 'utf8')
const payload = {
  files,
  wasm: wasm.toString('base64'),
  shader,
  wasmHash: sha(wasm),
  shaderHash: sha(shader),
}
const page = readFileSync('template.html', 'utf8')
  .replace('/*script*/', () => readFileSync('player.js', 'utf8'))
  .replace('__PACKED__', () => JSON.stringify(payload))
writeFileSync('.build/index.html', page)
console.log(
  files.map(({ name, nodes, count }) => ({ name, nodes, count })),
  Buffer.byteLength(page),
)
