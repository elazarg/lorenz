// Minimal host for certified Lorenz modules. This invokes WebAssembly directly.
// Use 'lorenz certify' with the intended source before running a submitted file.
import { readFileSync } from 'node:fs'
import { pathToFileURL } from 'node:url'

function u32(n) {
  if (!Number.isInteger(n) || n < 0 || n > 0xffffffff) {
    throw new Error('expected an unsigned 32-bit argument')
  }
  return n
}

function readReceipt(bytes, start, cells) {
  let pos = start
  function byte() {
    if (pos >= bytes.length) throw new Error('truncated receipt')
    return bytes[pos++]
  }
  function nat(bits = 224n) {
    let n = 0n
    for (let shift = 0n; shift < bits; shift += 7n) {
      const b = byte()
      n |= BigInt(b & 127) << shift
      if (b < 128) return n
    }
    throw new Error('oversize amount')
  }
  function sequence(read) {
    const n = nat()
    if (n > bytes.length - pos) throw new Error('truncated sequence')
    return Array.from({length: Number(n)}, read)
  }
  function demand() {
    const peak = nat(), k = nat()
    return {peak, net: k & 1n ? -(k / 2n) - 1n : k / 2n}
  }
  function scalar() {
    const n = Number(nat(32n))
    if (n >= 0xd800 && n <= 0xdfff) throw new Error('invalid character')
    return String.fromCodePoint(n)
  }
  function buffer(kind) {
    const capacity = nat()
    const words = sequence(() => u32(Number(nat(32n))))
    if (words.length > capacity) throw new Error(`invalid ${kind}`)
    return {kind, capacity, words}
  }
  function event() {
    switch (byte()) {
      case 0: {
        const name = sequence(scalar).join('')
        const kind = ['grant', 'split', 'short', 'merge', 'spend', 'return'][byte()]
        if (kind === undefined) throw new Error('unknown quota movement')
        return {kind, name, amount: nat(), gap: kind === 'short' ? nat() : 0n}
      }
      case 1: return buffer('drop')
      case 2: return {kind: 'ready', width: nat()}
      case 3: {
        const width = nat(), gap = nat() - BigInt(cells)
        if (gap <= 0n) throw new Error('invalid refusal')
        return {kind: 'refused', width, gap}
      }
      case 4: return buffer('publish')
      default: throw new Error('unknown event')
    }
  }
  if (start < 4 || bytes[0] !== 86 || bytes[1] !== 82 || bytes[2] !== 1 || bytes[3] !== 0) {
    throw new Error('expected a Lorenz pool receipt')
  }
  const receipt = {steps: demand(), cells: demand(), frames: demand(), trace: sequence(event)}
  // Preserve the release audit and the result shape of older programs.
  const published = receipt.trace.filter(e => e.kind === 'publish')
  if (published.length) receipt.published = published.map(({capacity, words}) => ({capacity, words}))
  return receipt
}

function describe(e) {
  switch (e.kind) {
    case 'drop':
    case 'publish': return `${e.kind} length=${e.words.length} capacity=${e.capacity} words=[${e.words}]`
    case 'ready': return `reserve ${e.width} -> ready`
    case 'refused': return `reserve ${e.width} -> refused (short by ${e.gap})`
    case 'short': return `quota ${e.name} split ${e.amount} -> refused (short by ${e.gap})`
    default: return `quota ${e.name} ${e.kind} ${e.amount}`
  }
}

export function format(r) {
  if (r === null) return 'denied'
  if (typeof r === 'number') return String(r)
  const bill = `grant=${r.steps.peak} work=${r.steps.net} cells=${r.cells.peak} frames=${r.frames.peak}`
  return [...r.trace.map(describe), bill].join('\n')
}

export function load(bytes) {
  const module = new WebAssembly.Module(bytes)
  const {run, memory} = new WebAssembly.Instance(module, {}).exports
  return (...args) => {
    if (args.length !== run.length) throw new Error(`expected ${run.length} arguments`)
    const result = run(...args.map(u32)) >>> 0
    if (!memory) return result
    return result === 0 ? null : readReceipt(new Uint8Array(memory.buffer), result, args[1])
  }
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  try {
    const [path, ...words] = process.argv.slice(2)
    if (!path || words.some(w => !/^[0-9]+$/.test(w))) {
      throw new Error('usage: node tools/run.mjs MODULE.wasm [UNSIGNED ...]')
    }
    const run = load(readFileSync(path))
    const result = run(...words.map(Number))
    console.log(format(result))
    if (result === null) process.exitCode = 1
  } catch (e) {
    console.error(e.message)
    process.exitCode = 2
  }
}
