// Host for certified Lorenz plugins. Check submitted bytes with lorenz certify
// first. The host owns the allowance and copies the payload before publishing.
import { readFileSync, writeFileSync } from 'node:fs'
import { pathToFileURL } from 'node:url'

function word(n) {
  if (!Number.isInteger(n) || n < 0 || n > 0xffffffff) throw Error('expected an unsigned 32-bit word')
  return n
}

export function load(bytes) {
  let active
  const instance = new WebAssembly.Instance(new WebAssembly.Module(bytes), {
    lorenz: {
      publish(address, count) {
        const offset = address >>> 0, size = count >>> 0
        if (!active || active.spent || !active.calls) throw Error('unfunded host call')
        active.spent = 1
        const view = new DataView(instance.exports.memory.buffer)
        if (offset % 4 || offset < 4 * active.input || offset + 4 * size > view.byteLength ||
            active.input + size > active.cells) throw Error('invalid publication interval')
        const payload = Array.from({ length: size }, (_, i) => view.getUint32(offset + 4 * i, true))
        active.sent = payload
        const ok = active.publish(Object.freeze(payload))
        if (typeof ok !== 'boolean') throw Error('the host must return a synchronous Boolean reply')
        active.status = ok ? 4 : 3
        return Number(ok)
      }
    }
  })
  const { memory, run } = instance.exports
  return function invoke(input, args, publish = () => true) {
    if (active) throw Error('cannot reenter this plugin instance')
    if (args.length + 1 !== run.length) throw Error(`expected ${run.length - 1} arguments after input`)
    const n = word(input.length)
    const [steps, cells, frames, calls, ...words] = args.map(word)
    const view = new DataView(memory.buffer)
    // An oversized vector is denied by the first instruction sequence.
    // It may be too large even to stage in the fixed memory.
    if (4 * n <= view.byteLength) {
      for (let i = 0; i < n; i++) view.setUint32(4 * i, word(input[i]), true)
    }
    active = { input: n, cells, calls, publish, spent: 0, sent: null }
    try {
      const status = run(n, steps, cells, frames, calls, ...words)
      const { sent, spent } = active
      if ((spent && status !== active.status) || (!spent && (status < 0 || status > 2))) {
        throw Error('inconsistent plugin reply')
      }
      return { status, sent, spent, remaining: calls - spent }
    } finally {
      active = undefined
    }
  }
}

function parse(s) {
  if (!/^[0-9]+$/.test(s)) throw Error('expected an unsigned decimal word')
  return word(Number(s))
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  try {
    const [path, ...args] = process.argv.slice(2)
    const source = args.shift()
    const input = source === '--bytes' ? readFileSync(args.shift())
      : source === '-' ? [] : source?.split(',').map(parse)
    if (!path || !input || args.length < 4) {
      throw Error('usage: node tools/plugin.mjs MODULE (CSV | --bytes PATH) STEPS CELLS FRAMES CALLS [WORD ...] [--refuse | --write PATH]')
    }
    let publish
    if (args.at(-1) === '--refuse') {
      args.pop()
      publish = () => false
    } else if (args.at(-2) === '--write') {
      const [_, destination] = args.splice(-2)
      publish = payload => {
        if (payload.some(x => x > 255)) return false
        try {
          writeFileSync(destination, Buffer.from(payload), { flag: 'wx' })
          return true
        } catch {
          return false
        }
      }
    }
    const run = load(readFileSync(path))
    console.log(JSON.stringify(run(input, args.map(parse), publish)))
  } catch (error) {
    console.error(error.message)
    process.exitCode = 2
  }
}
