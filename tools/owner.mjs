// A move invalidates this handle. Callers can still keep ordinary JS copies.
import {loadCertified} from './plugin.mjs'

const owners = new WeakMap()

function current(handle) {
  const state = owners.get(handle)
  if (!state) throw Error('invalid or moved owner')
  if (state.busy) throw Error('cannot reenter an owner operation')
  return state
}

// A fresh handle has a dense prefix. A return can either replace the
// prefix or retain it and add a suffix. Both require explicit restaging.
function handle(prefix, offer = null) {
  const owner = Object.freeze({
    get length() {
      const {prefix, suffix} = current(this)
      return prefix.length + (suffix?.length ?? 0)
    },
    get capacity() { return current(this).capacity },
    read() {
      const {prefix, suffix} = current(this)
      return prefix.concat(suffix ?? [])
    },

    // Discard unused capacity. The next call pays to stage the dense input again.
    compact() {
      const {prefix, suffix} = current(this)
      const words = suffix?.length ? Object.freeze(prefix.concat(suffix)) : prefix
      const next = handle(words)
      owners.delete(this)
      return next
    }
  })
  owners.set(owner, {
    prefix, capacity: offer?.capacity ?? prefix.length, suffix: offer?.suffix,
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
  const words = Object.freeze(Array.from(values, u32))
  return handle(words)
}

// A rewrite-v2 return can retain the original input. These reports
// contain just the eight metadata words and use tags 4 through 6.
function decode(packet, prefix, abi) {
  const rewrite = abi !== 'append-v1'
  const [code, capacity, s, sr, c, cr, f, fr] = rewrite ? packet.slice(-8) : packet
  const retain = abi === 'rewrite-v2' && code >= 4
  const arm = retain ? code - 4 : code
  const words = retain ? prefix : Object.freeze(rewrite ? packet.slice(0, -8) : packet.slice(8))
  const initialized = rewrite ? words.length : prefix.length + words.length
  if (packet.length < 8 || arm > 2 || (retain && packet.length !== 8) || capacity < initialized) {
    throw Error('invalid owner report')
  }
  const gate = (peak, refund) => Object.freeze({peak, refund})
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

// Certify once at a fixed input length, applying replacements in order.
// The logical request is [fuel, space, depth, ...procedureWords]. Each run
// takes a fresh outer grant {steps, cells, frames, calls}, defaulting to the quote.
export function loadOwner(bytes, source, {name, upto, length, replace = [], same = false}) {
  const flags = ['--owner', name, '--upto', String(u32(upto))]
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
    if (!state.fresh) throw Error('compact the returned owner before staging it again')
    active = state.busy = true
    try {
      const args = [outer.steps, outer.cells, outer.frames, outer.calls, ...request]
      let offer = null
      const receipt = execute(state.prefix, args, packet => {
        offer = decode(packet, state.prefix, quote.ownerABI)
        return publish(offer)
      })
      const owner = receipt.status === 4 ? handle(rewrite ? offer.data : state.prefix, offer) : null
      if (owner) owners.delete(input)
      return Object.freeze({...receipt, offer, owner})
    } finally {
      active = state.busy = false
    }
  }
  return Object.freeze(Object.assign(run, {quote}))
}
