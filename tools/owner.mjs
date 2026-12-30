// A move invalidates this handle. Callers can still keep ordinary JS copies.
import {loadCertified} from './plugin.mjs'

const owners = new WeakMap()

function current(handle) {
  const state = owners.get(handle)
  if (!state) throw Error('invalid or moved owner')
  if (state.busy) throw Error('cannot reenter an owner operation')
  return state
}

// A fresh handle has a dense prefix. A returned handle holds that same
// snapshot plus the reported suffix, which may itself be empty.
function handle(prefix, capacity, suffix = null) {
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
      const next = handle(words, words.length)
      owners.delete(this)
      return next
    }
  })
  owners.set(owner, {prefix, capacity, suffix, busy: false})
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
  return handle(words, words.length)
}

// Owner.Report encodes the peak and refund for each logical resource.
// Only an initialized suffix crosses the boundary, including on a right return.
function decode(packet, length) {
  const [code, capacity, s, sr, c, cr, f, fr, ...suffix] = packet
  if (packet.length < 8 || code > 2 || capacity < length + suffix.length) {
    throw Error('invalid owner report')
  }
  const gate = (peak, refund) => Object.freeze({peak, refund})
  const usage = Object.freeze({steps: gate(s, sr), cells: gate(c, cr), frames: gate(f, fr)})
  const tag = ['array', 'left', 'right'][code]
  return Object.freeze({tag, capacity, usage, suffix: Object.freeze(suffix)})
}

// Certify once for a fixed input length. The logical request is
// [fuel, space, depth, ...procedureWords]. Each run takes a fresh outer
// grant {steps, cells, frames, calls}, defaulting to the certified quote.
export function loadOwner(bytes, source, {name, upto, length}) {
  const flags = ['--owner', name, '--upto', String(u32(upto))]
  const execute = loadCertified(bytes, source, [length], flags)
  const {quote} = execute
  if (!Object.hasOwn(quote, 'ownerABI') || quote.ownerABI !== 'append-v1' ||
      !Number.isInteger(quote.wordCount) || quote.wordCount < 3) {
    throw Error('expected a certified append-v1 owner procedure')
  }
  let active = false
  function run(input, request, outer = quote.source, publish = () => true) {
    if (active) throw Error('cannot reenter this plugin instance')
    const state = current(input)
    if (state.suffix !== null) throw Error('compact the returned owner before staging it again')
    active = state.busy = true
    try {
      const args = [outer.steps, outer.cells, outer.frames, outer.calls, ...request]
      let offer = null
      const receipt = execute(state.prefix, args, packet => {
        offer = decode(packet, state.prefix.length)
        return publish(offer)
      })
      const owner = receipt.status === 4 ? handle(state.prefix, offer.capacity, offer.suffix) : null
      if (owner) owners.delete(input)
      return Object.freeze({...receipt, offer, owner})
    } finally {
      active = state.busy = false
    }
  }
  return Object.freeze(Object.assign(run, {quote}))
}
