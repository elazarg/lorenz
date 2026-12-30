// A move invalidates this handle. Callers can still keep ordinary JS copies.
import {installCertified, loadCertified} from './plugin.mjs'

const owners = new WeakMap()
let preparing = false

function available(handle) {
  const state = owners.get(handle)
  if (!state) throw Error('invalid or moved owner')
  if (state.busy) throw Error('cannot reenter an owner operation')
  return state
}

function current(handle) {
  if (preparing) throw Error('cannot reenter an owner operation')
  return available(handle)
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

function reader(state, abi) {
  if (abi === 'append-v1') return state.data // only asks for length
  if (!state.data.previous) return state.data.words
  // The transport gate checks length before it reads any elements.
  return new Proxy(state.data, {get(data, key) {
    return key === 'length' ? data.length : prefix(state)[key]
  }})
}

function handle(data, capacity) {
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
    data, capacity: capacity ?? data.length, fresh: capacity === undefined, busy: false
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
function regrant(steps, cells, frames, usage) {
  const remaining = (n, g) => n - g.peak + g.refund
  return Object.freeze([remaining(steps, usage.steps), cells, remaining(frames, usage.frames)])
}

// Release drop before staging fresh inputs. Include every other owner
// sharing this grant in inputs. Denial leaves all handles live. Success
// moves their immutable chunks without reading any words and returns
// handles ready for resume. See Owner.Handoff.usage_eq.
export function prepareOwners(inputs, grant, drop = []) {
  // A proxy can run code even while exposing the first handle. Exclude
  // nested owner operations until every argument has been captured.
  if (preparing) throw Error('cannot reenter an owner operation')
  preparing = true
  try {
    const used = new Set(), keep = []
    let initial = 0n, final = 0n, steps = 0n
    function collect(list, release) {
      if (!Array.isArray(list)) throw TypeError('expected an array of owners')
      const count = u32(list.length)
      for (let i = 0; i < count; i++) {
        const owner = Object.getOwnPropertyDescriptor(list, i)?.value
        if (used.has(owner)) throw Error('owner handles must be distinct')
        const state = available(owner)
        used.add(owner)
        const size = BigInt(state.capacity) + 1n
        if (state.fresh) {
          if (release) throw Error('cannot drop a fresh owner')
          steps += BigInt(state.data.length) + 3n
        } else initial += size
        if (release) steps++
        else {
          final += size
          keep.push(state)
        }
      }
    }
    collect(inputs, false)
    collect(drop, true)
    if ((!Array.isArray(grant) && !ArrayBuffer.isView(grant)) || grant.length !== 3) {
      throw TypeError('expected an owner grant of three words')
    }
    const fuel = u32(grant[0]), cells = u32(grant[1]), frames = u32(grant[2])
    const peak = initial > final ? initial : final
    if (steps > fuel || peak > cells) return null
    // The grant bounds all conversions to Number.
    const usage = Object.freeze({
      steps: gate(Number(steps), 0),
      cells: gate(Number(peak), Number(peak - final)),
      frames: gate(0, 0)
    })
    const next = Object.freeze(keep.map(s => handle(s.data, s.capacity)))
    const result = Object.freeze({owners: next, usage, regrant: regrant(fuel, cells, frames, usage)})
    for (const owner of used) owners.delete(owner)
    return result
  } finally {
    preparing = false
  }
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

// Only append-v1 puts its metadata first. Extend also returns just the
// suffix. A rewrite-v2 footer with tag 4 through 6 retains the input.
function decode(packet, state, abi) {
  const header = abi === 'append-v1'
  const suffix = header || abi === 'extend-v1'
  const [code, capacity, s, sr, c, cr, f, fr] = header ? packet : packet.slice(-8)
  const retain = abi === 'rewrite-v2' && code >= 4
  const arm = retain ? code - 4 : code
  const words = retain ? prefix(state) : Object.freeze(header ? packet.slice(8) : packet.slice(0, -8))
  const initialized = suffix ? state.data.length + words.length : words.length
  if (packet.length < 8 || arm > 2 || (retain && packet.length !== 8) || capacity < initialized) {
    throw Error('invalid owner report')
  }
  const usage = Object.freeze({steps: gate(s, sr), cells: gate(c, cr), frames: gate(f, fr)})
  const tag = ['array', 'left', 'right'][arm]
  return Object.freeze({tag, capacity, usage, [suffix ? 'suffix' : 'data']: words})
}

// Capturing the handles once prevents changes to the caller's array
// during the request from redirecting the move.
function pair(input) {
  if (!Array.isArray(input) || input.length !== 2) throw TypeError('expected [destination, source] owners')
  const dst = Object.getOwnPropertyDescriptor(input, 0)?.value
  const src = Object.getOwnPropertyDescriptor(input, 1)?.value
  if (dst === src) throw Error('destination and source owners must be distinct')
  return [dst, src]
}

function privateWords(dst, src, resumed) {
  const spare = x => x.capacity - x.data.length
  if (!src) return resumed ? [spare(dst)] : []
  return resumed ? [spare(src), dst.data.length, spare(dst)] : [dst.data.length]
}

function replacementPath(path) {
  if (typeof path !== 'string' || !path.trim() ||
      path.includes('\0') || path.trimStart().startsWith('-')) {
    throw TypeError('expected a nonempty replacement path without a leading dash')
  }
  return path
}

function ownerFlags(name, upto, resume, replace, same) {
  if (typeof name !== 'string' || !name.trim() || name.trimStart().startsWith('-')) {
    throw TypeError('expected an owner procedure name')
  }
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
  return flags
}

// Certify at a fixed reader length. An extension takes [dst, src] and
// reads only src. Supplying resume, even zero, requires returned handles.
// The logical request is [fuel, space, depth, ...procedureWords]. Each run
// takes a fresh outer grant {steps, cells, frames, calls}, defaulting to the quote.
export function loadOwner(bytes, source, {name, upto, length, resume, replace = [], same = false}) {
  const flags = ownerFlags(name, upto, resume, replace, same)
  return ownerRunner(loadCertified(bytes, source, [length], flags), resume !== undefined)
}

// Install one owner image. The reader may be shorter than the owner's
// input limit, for example when only the source of an append is bounded.
export function installOwner(bytes, source, {name, upto, maxLength = upto, resume, replace = [], same = false}) {
  const flags = ownerFlags(name, upto, resume, replace, same)
  if (u32(maxLength) > upto) throw RangeError('maximum reader length exceeds the owner limit')
  const bind = installCertified(bytes, source, maxLength, flags)
  const at = length => ownerRunner(bind(length), resume !== undefined)
  return Object.freeze(Object.assign(at, {guest: bind.guest}))
}

function ownerRunner(execute, resumed) {
  const {quote} = execute
  // Certification validates the ABI name when present.
  if (!Object.hasOwn(quote, 'ownerABI')) throw Error('expected a certified owner procedure')
  const abi = quote.ownerABI
  let active = false
  function run(input, request, outer = quote.source, publish = () => true) {
    if (active) throw Error('cannot reenter this plugin instance')
    active = true
    let states = []
    try {
      const inputs = abi === 'extend-v1' ? pair(input) : [input]
      states = inputs.map(current)
      for (const state of states) {
        if (!resumed && !state.fresh) throw Error('compact the returned owner before staging it again')
        if (resumed && state.fresh) throw Error('resume requires a returned owner')
        state.busy = true
      }
      const [dst, src] = states
      const args = [outer.steps, outer.cells, outer.frames, outer.calls, ...request]
      args.splice(7, 0, ...privateWords(dst, src, resumed))
      let offer = null
      const receipt = execute(reader(src ?? dst, abi), args, packet => {
        offer = decode(packet, dst, abi)
        return publish(offer)
      })
      const result = {...receipt, offer, owner: null}
      if (src) result.source = null
      if (receipt.status === 4) {
        const data = offer.suffix ? chunk(offer.suffix, dst.data) : chunk(offer.data)
        result.owner = handle(data, offer.capacity)
        if (src) result.source = handle(src.data, src.capacity)
        result.regrant = regrant(args[4], args[5], args[6], offer.usage)
        for (const owner of inputs) owners.delete(owner)
      }
      return Object.freeze(result)
    } finally {
      for (const state of states) state.busy = false
      active = false
    }
  }
  return Object.freeze(Object.assign(run, {quote}))
}
