const pack = __PACKED__
const byId = (id) => document.getElementById(id)
const bytes = (s) => Uint8Array.from(atob(s), (x) => x.charCodeAt(0))
const now = () => performance.now()
const stride = 515
const cap = 0xffffffff
async function digest(a) {
  const h = await crypto.subtle.digest('SHA-256', a)
  return [...new Uint8Array(h)]
    .map((x) => x.toString(16).padStart(2, '0'))
    .join('')
}
async function unpack(file) {
  const time = now()
  const stream = new Blob([bytes(file.packed)])
    .stream()
    .pipeThrough(new DecompressionStream('gzip'))
  const data = await new Response(stream).arrayBuffer()
  if (
    data.byteLength !== file.nodes * 20 + file.count * 4 ||
    (await digest(data)) !== file.hash
  )
    throw Error('input mismatch')
  return {
    dag: new Uint32Array(data, 0, file.nodes * 5),
    ids: new Uint32Array(data, file.nodes * 20),
    loadMs: now() - time,
  }
}

// A separate recursive walk checks the producer's explicit stack machine.
function verify(dag, ids, words) {
  const rows = []
  const stop = Symbol()
  let beta = 0,
    zeta = 0,
    fallback = 0,
    lifts = 0,
    shifts = 0,
    nested = 0
  if (words.length !== ids.length * stride) throw Error('packet size')
  for (let i = 0; i < ids.length; i++) {
    const root = ids[i],
      pos = i * stride
    if (words[pos] !== root) throw Error('wrong root')
    const tag = dag[root * 5]
    const lhs = dag[root * 5 + 1]
    if (tag !== 5 && !(tag === 2 && dag[lhs * 5] === 3))
      throw Error('wrong redex')
    const body = tag === 5 ? dag[root * 5 + 2] : dag[lhs * 5 + 2]
    let visits = 0
    const edits = []
    function walk(id, d, pending) {
      if (++visits > 8192) throw stop
      const offset = 5 * id
      const kind = dag[offset],
        a = dag[offset + 1],
        b = dag[offset + 2],
        c = dag[offset + 3]
      if (dag[offset + 4] <= d) return
      if (kind === 1) {
        if (edits.length >= 512) throw stop
        edits.push(a > d ? a - 1 : 2 ** 31 + d)
        return
      }
      if (pending + 3 > 64) throw stop
      if (kind === 6) return walk(a, d, pending)
      walk(a, d, pending + (kind === 5 ? 2 : 1))
      if (kind === 5) walk(c, d, pending + 1)
      walk(b, d + (kind === 2 ? 0 : 1), pending)
    }
    try {
      walk(body, 0, 0)
    } catch (e) {
      if (e !== stop) throw e
      if (words[pos + 1] !== cap || words[pos + 2] !== 0)
        throw Error('cap was not signaled')
      fallback++
      rows.push([root, 0])
      continue
    }
    if (words[pos + 1] !== edits.length || words[pos + 2] !== visits)
      throw Error('wrong edit or visit count')
    for (let j = 0; j < edits.length; j++) {
      if (words[pos + 3 + j] !== edits[j]) throw Error('wrong substitution')
      if (edits[j] >= 2 ** 31) lifts++
      else shifts++
      if (edits[j] > 2 ** 31) nested++
    }
    if (tag === 2) beta++
    else zeta++
    rows.push([
      root,
      visits,
      ...words.subarray(pos + 3, pos + 3 + edits.length),
    ])
  }
  return { beta, zeta, fallback, lifts, nested, shifts, rows }
}

async function wasmProducer() {
  const { instance } = await WebAssembly.instantiate(bytes(pack.wasm))
  const { memory, produce } = instance.exports
  const largest = Math.max(
    ...pack.files.map((f) => f.nodes * 20 + f.count * (stride + 1) * 4),
  )
  const ptr = memory.grow(Math.ceil(largest / 65536)) * 65536
  return {
    prepare(dag, ids) {
      const r = ptr + dag.byteLength,
        o = r + ids.byteLength
      new Uint32Array(memory.buffer, ptr, dag.length).set(dag)
      new Uint32Array(memory.buffer, r, ids.length).set(ids)
      const out = new Uint32Array(memory.buffer, o, stride * ids.length)
      return {
        run() {
          produce(ptr, dag.length / 5, r, ids.length, o)
          return out
        },
      }
    },
  }
}

async function gpuProducer() {
  const a = await navigator.gpu?.requestAdapter({
    powerPreference: 'high-performance',
  })
  if (!a || a.info?.isFallbackAdapter)
    throw Error('Hardware WebGPU unavailable. Run WASM instead.')
  const { vendor, architecture, isFallbackAdapter } = a.info
  const d = await a.requestDevice()
  d.pushErrorScope('validation')
  let fault
  d.onuncapturederror = (e) => {
    fault = e.error
  }
  d.lost.then((x) => {
    fault = Error(x.message || 'lost device')
  })
  const pipeline = await d.createComputePipelineAsync({
    layout: 'auto',
    compute: {
      module: d.createShaderModule({ code: pack.shader }),
      entryPoint: 'main',
    },
  })
  const U = GPUBufferUsage
  return {
    adapter: { vendor, architecture, isFallbackAdapter },
    destroy: () => d.destroy(),
    async prepare(dag, ids) {
      const create = (size, usage) => d.createBuffer({ size, usage })
      const send = (input) => {
        const buffer = create(input.byteLength, U.STORAGE | U.COPY_DST)
        d.queue.writeBuffer(buffer, 0, input)
        return buffer
      }
      const graph = send(dag),
        roots = send(ids)
      const size = ids.length * stride * 4
      const result = create(size, U.STORAGE | U.COPY_SRC)
      const read = create(size, U.MAP_READ | U.COPY_DST)
      const group = d.createBindGroup({
        layout: pipeline.getBindGroupLayout(0),
        entries: [graph, roots, result].map((buffer, binding) => ({
          binding,
          resource: { buffer },
        })),
      })
      await d.queue.onSubmittedWorkDone()
      return {
        async run() {
          const encoder = d.createCommandEncoder()
          const pass = encoder.beginComputePass()
          pass.setPipeline(pipeline)
          pass.setBindGroup(0, group)
          pass.dispatchWorkgroups(Math.ceil(ids.length / 32))
          pass.end()
          encoder.copyBufferToBuffer(result, 0, read, 0, size)
          d.queue.submit([encoder.finish()])
          await read.mapAsync(GPUMapMode.READ)
          const out = new Uint32Array(read.getMappedRange().slice(0))
          read.unmap()
          if (fault) throw fault
          return out
        },
        destroy() {
          for (const b of [graph, roots, result, read]) b.destroy()
        },
      }
    },
    async check() {
      const error = await d.popErrorScope()
      if (error || fault) throw error || fault
    },
  }
}

async function benchmark(backend) {
  const started = now()
  const device = backend === 'gpu' ? await gpuProducer() : await wasmProducer()
  const setupMs = now() - started
  const results = []
  try {
    for (const file of pack.files) {
      const { dag, ids, loadMs } = await unpack(file)
      const start = now()
      const session = await device.prepare(dag, ids)
      const uploadMs = now() - start
      const producerMs = [],
        cpuMs = []
      let stats, hash
      for (let pass = 0; pass < 5; pass++) {
        const t = now()
        const output = await session.run()
        const v = now()
        producerMs.push(v - t)
        stats = verify(dag, ids, output)
        cpuMs.push(now() - v)
        const key = await digest(
          new TextEncoder().encode(JSON.stringify(stats.rows)),
        )
        if (hash && hash !== key) throw Error('inconsistent output')
        hash = key
      }
      session.destroy?.()
      results.push({
        name: file.name,
        source: file.source,
        projection: file.hash,
        nodes: file.nodes,
        sites: file.count,
        loadMs,
        uploadMs,
        producerMs,
        cpuMs,
        hash,
        ...stats,
      })
    }
    await device.check?.()
    return {
      backend,
      setupMs,
      adapter: device.adapter,
      wasmHash: pack.wasmHash,
      shaderHash: pack.shaderHash,
      results,
    }
  } finally {
    device.destroy?.()
  }
}

window.benchmark = benchmark
const number = (n) => n.toLocaleString('en-US')
const median = (a) => [...a].sort((x, y) => x - y)[2]
let latest
async function display(backend) {
  const state = byId('status')
  byId('save').hidden = true
  byId('rows').textContent = ''
  for (const button of document.querySelectorAll('button'))
    button.disabled = true
  state.textContent = 'Walking all four expression graphs…'
  try {
    latest = await benchmark(backend)
    const results = latest.results
    for (const r of results) {
      const tr = document.createElement('tr')
      for (const text of [
        r.name,
        number(r.beta),
        number(r.zeta),
        number(r.fallback),
        median(r.producerMs).toFixed(2),
        median(r.cpuMs).toFixed(2),
      ]) {
        const td = document.createElement('td')
        td.textContent = text
        tr.append(td)
      }
      byId('rows').append(tr)
    }
    const sum = (k) => results.reduce((a, r) => a + r[k], 0)
    const device = latest.adapter
      ? latest.adapter.vendor + ' ' + latest.adapter.architecture
      : 'WebAssembly'
    state.textContent =
      device +
      ' · ' +
      number(sum('beta') + sum('zeta')) +
      ' scripts matched the CPU walk. ' +
      number(sum('fallback')) +
      ' require fallback.'
    byId('save').hidden = false
  } catch (e) {
    state.textContent = String(e)
  } finally {
    for (const button of document.querySelectorAll('button'))
      button.disabled = false
  }
}
byId('wasm').onclick = () => display('wasm')
byId('gpu').onclick = () => display('gpu')
byId('save').onclick = () => {
  const a = document.createElement('a')
  a.href = URL.createObjectURL(
    new Blob([JSON.stringify(latest)], { type: 'application/json' }),
  )
  a.download = 'device-' + latest.backend + '.json'
  a.click()
  setTimeout(() => URL.revokeObjectURL(a.href), 5000)
}
