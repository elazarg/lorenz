// A move invalidates this handle. Callers can still keep ordinary JS copies.
import {loadCertified} from './plugin.mjs'

const owners = new WeakMap()

function current(handle) {
  const state = owners.get(handle)
  if (!state) throw Error('invalid or moved owner')
  if (state.busy) throw Error('cannot reenter an owner operation')
  return state
}

// Append shares immutable chunks. A read, compaction or admitted rewrite
// flattens them once without keeping a chain of old handles or receipts.
function chunk(words, previous = null) {
  if (previous && !words.length) return previous
  return {words, previous, length: (previous?.length ?? 0) + words.length}
}

function prefix(state) {
  if (state.data.previous) {
    const flat = new Array(state.data.length)
    for (let part = state.data; part; part = part.previous) {
      const start = part.length - part.words.length
      for (let i = 0; i < part.words.length; i++) flat[start + i] = part.words[i]
    }
    state.data = chunk(Object.freeze(flat))
  }
  return state.data.words
}

function reader(state, rewrite) {
  if (!rewrite) return state.data // append-v1 only asks for length
  if (!state.data.previous) return state.data.words
  // The transport gate checks length before it reads any elements.
  return new Proxy(state.data, {get(data, key) {
    return key === 'length' ? data.length : prefix(state)[key]
  }})
}

function handle(data, offer = null) {
  const owner = Object.freeze({
    get length() { return current(this).data.length },
    get capacity() { return current(this).capacity },
    read() { return prefix(current(this)).slice() },

    // Discard unused capacity. The next call pays to stage the dense input again.
    compact() {
      const next = handle(chunk(prefix(current(this))))
      owners.delete(this)
      return next
    }
  })
  owners.set(owner, {
    data, capacity: offer?.capacity ?? data.length,
    fresh: offer === null, busy: false
  })
  return owner
}

function u32(x) {
  if (!Number.isInteger(x) || x < 0 || x > 0xffffffff) throw Error('expected an unsigned 32-bit word')
  return x
}

export function dense(values) {
  if (!Array.isArray(values) && !(ArrayBuffer.isView(values) && values.length !== undefined)) {
    throw TypeError('expected an array of words')
  }
  return handle(chunk(Object.freeze(Array.from(values, u32))))
}

const gate = (peak, refund) => Object.freeze({peak, refund})

// The next procedure shares the total cell budget. Its own entry
// charges the capacity it receives. Only accepted calls can continue.
function regrant(args, usage) {
  const remaining = (n, g) => n - g.peak + g.refund
  return Object.freeze([remaining(args[4], usage.steps), args[5], remaining(args[6], usage.frames)])
}

// Combine the procedure receipts of consecutive accepted calls. Cells
// overlap at the handoff, so only the last occupancy is still live.
// This is Owner.compose in Lorenz/Owner/Carry.lean.
export function composeUsage(previous, next) {
  function exact(n) {
    if (!Number.isSafeInteger(n) || n < 0) throw RangeError('unrepresentable owner usage')
    return n
  }
  function combine(a, b) {
    const gap = b.peak - a.refund
    return gate(exact(a.peak + Math.max(0, gap)), exact(b.refund + Math.max(0, -gap)))
  }
  const peak = Math.max(previous.cells.peak, next.cells.peak)
  return Object.freeze({
    steps: combine(previous.steps, next.steps),
    cells: gate(exact(peak), exact(peak - next.cells.peak + next.cells.refund)),
    frames: combine(previous.frames, next.frames)
  })
}

// A rewrite-v2 return can retain the original input. These reports
// contain just the eight metadata words and use tags 4 through 6.
function decode(packet, state, abi) {
  const rewrite = abi !== 'append-v1'
  const [code, capacity, s, sr, c, cr, f, fr] = rewrite ? packet.slice(-8) : packet
  const retain = abi === 'rewrite-v2' && code >= 4
  const arm = retain ? code - 4 : code
  const words = retain ? prefix(state) : Object.freeze(rewrite ? packet.slice(0, -8) : packet.slice(8))
  const initialized = rewrite ? words.length : state.data.length + words.length
  if (packet.length < 8 || arm > 2 || (retain && packet.length !== 8) || capacity < initialized) {
    throw Error('invalid owner report')
  }
  const usage = Object.freeze({steps: gate(s, sr), cells: gate(c, cr), frames: gate(f, fr)})
  const tag = ['array', 'left', 'right'][arm]
  return Object.freeze({tag, capacity, usage, [rewrite ? 'data' : 'suffix']: words})
}

function replacementPath(path) {
  if (typeof path !== 'string' || !path.trim() ||
      path.includes('\0') || path.trimStart().startsWith('-')) {
    throw TypeError('expected a nonempty replacement path without a leading dash')
  }
  return path
}

// Certify at a fixed length. Supplying resume, even zero, requires a
// returned handle. Its actual spare is private and may vary between calls.
// The logical request is [fuel, space, depth, ...procedureWords]. Each run
// takes a fresh outer grant {steps, cells, frames, calls}, defaulting to the quote.
export function loadOwner(bytes, source, {name, upto, length, resume, replace = [], same = false}) {
  const flags = ['--owner', name, '--upto', String(u32(upto))]
  if (resume !== undefined) flags.push('--resume', String(u32(resume)))
  if (!Array.isArray(replace)) throw TypeError('expected an array of replacement pairs')
  if (typeof same !== 'boolean') throw TypeError('expected a boolean for same')
  if (same && !replace.length) throw TypeError('same requires replacements')
  for (let i = 0; i < replace.length; i++) {
    const pair = replace[i]
    if (!Array.isArray(pair) || pair.length !== 2) throw TypeError('expected a replacement pair')
    flags.push('--replace', replacementPath(pair[0]), replacementPath(pair[1]))
  }
  if (same) flags.push('--same')
  const execute = loadCertified(bytes, source, [length], flags)
  const {quote} = execute
  // loadCertified validates the ABI name when present.
  if (!Object.hasOwn(quote, 'ownerABI')) throw Error('expected a certified owner procedure')
  const rewrite = quote.ownerABI !== 'append-v1'
  let active = false
  function run(input, request, outer = quote.source, publish = () => true) {
    if (active) throw Error('cannot reenter this plugin instance')
    const state = current(input)
    if (resume === undefined && !state.fresh) throw Error('compact the returned owner before staging it again')
    if (resume !== undefined && state.fresh) throw Error('resume requires a returned owner')
    active = state.busy = true
    try {
      const args = [outer.steps, outer.cells, outer.frames, outer.calls, ...request]
      if (resume !== undefined) args.splice(7, 0, state.capacity - state.data.length)
      let offer = null
      const receipt = execute(reader(state, rewrite), args, packet => {
        offer = decode(packet, state, quote.ownerABI)
        return publish(offer)
      })
      if (receipt.status !== 4) return Object.freeze({...receipt, offer, owner: null})
      const owner = handle(rewrite ? chunk(offer.data) : chunk(offer.suffix, state.data), offer)
      owners.delete(input)
      return Object.freeze({...receipt, offer, owner, regrant: regrant(args, offer.usage)})
    } finally {
      active = state.busy = false
    }
  }
  return Object.freeze(Object.assign(run, {quote}))
}
