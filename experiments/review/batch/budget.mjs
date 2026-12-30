// Reserve for a complete request before touching the bytes or taking the
// policy snapshot. The ordinary driver also supports smaller, staged grants.
import {compileChecked} from './deploy.mjs'
import {openBatch, policies, fittingPolicies, policyPrice, installPolicy} from './driver.mjs'

function natural(n) {
  if (!Number.isSafeInteger(n) || n < 0) throw RangeError('expected a nonnegative integer')
  return n
}

// The selector uses the exact byte image in Proofs/BatchQuoteSweep.lean.
// Key order and the eight fields follow Batch.Quote.Fast.complete.
// Installation and the eight price queries are outside the worker grant.
let installedQuote
function loadQuote() {
  const {bytes} = compileChecked('quote','examples/compiler/batch-quote.lorlib',
    ['--word','quote','--sweep','axis','8','--min','request-ops','--request-ops','576'])
  return new WebAssembly.Instance(new WebAssembly.Module(bytes)).exports.run
}

let installedWindow
function loadWindow() {
  const {bytes} = compileChecked('window','examples/compiler/batch-window.lorlib',
    ['--word','ownerCells','--ops','96','--pages','0'])
  return new WebAssembly.Instance(new WebAssembly.Module(bytes)).exports.run
}

// The answer is the largest safe word grant, or null if no grant can
// guarantee an offer for every report that fits the audit. Long wires
// can only reach the decoder, so no owner needs funding for those.
export function responseOwner(bytes, audit, offer) {
  if (natural(bytes) > 13104 || natural(audit) > 4096) throw RangeError('batch size outside deployment')
  if (bytes > 2560) return {steps:0, cells:0, frames:0}
  const {steps,cells,frames} = offer
  if (natural(steps) > 0xffffffff || natural(cells) > 0xffffffff)
    throw RangeError('owner offer outside word range')
  if (natural(frames) < 2) return null
  const solve = installedWindow ??= loadWindow()
  const grant = solve(bytes, audit, steps, cells) >>> 0
  return grant ? {steps, cells:grant, frames:2} : null
}

function installPrices() {
  installedQuote ??= loadQuote()
  installedWindow ??= loadWindow()
}

// Install the five default images, optional policy and both quotation functions. Later
// requests need neither the compiler nor source files, even if they
// select another policy or have a previously unseen length.
export function installBatch({slots = false} = {}) {
  installPrices()
  const active = [...fittingPolicies()]
  if (slots) {
    policyPrice('slots',0)
    active.push('slots')
  }
  return Object.freeze(active)
}

// The supplier must keep the Rows gate and every lookup credit.
// The operation count of a different binary need not be monotone.
// Reserve the largest certified cost over all possible decoded lengths.
const adjustments = new WeakMap()
export function installSupplier(source, bytes, limits = {}) {
  const supplier = installPolicy(source, bytes, limits)
  const deltas = []
  let peak = 0
  for (let n = 0; n <= 512; n++) {
    const before = policyPrice('rows',n), after = supplier.price(n)
    for (const key of ['steps','cells','frames','calls'])
      if (after.source[key] !== before.source[key]) throw Error('supplier changed ' + key)
    peak = Math.max(peak, after.guest.ops)
    deltas.push(peak - before.guest.ops)
  }
  installPrices()
  adjustments.set(supplier,deltas)
  // The largest wire that can reach the supplier also maximizes the
  // joint charge on that branch (Installed.safe_iff). Checking the
  // rows separately cannot guarantee exact addition in JavaScript.
  if (!Number.isSafeInteger(quoteBatch(2560,0,supplier).guestOps))
    throw RangeError('combined guest reservation exceeds the safe integer range')
  return supplier
}

export function quoteBatch(bytes, audit = 0, provider = 'original') {
  const deltas = adjustments.get(provider)
  if (deltas) {
    const q = quoteBatch(bytes,audit,'rows')
    if (bytes <= 2560) q.guestOps += deltas[Math.min(512,bytes)]
    return q
  }
  // This provider has a higher ceiling than rows wherever it can run,
  // so only an explicit caller selects it. The two price changes come
  // from installed certificates at the maximum decoded length.
  if (provider === 'slots') {
    const q = quoteBatch(bytes,audit,'rows')
    if (bytes <= 2560) {
      const n = Math.min(bytes,512)
      const before = policyPrice('rows',n), after = policyPrice('slots',n)
      q.source.steps += after.source.steps - before.source.steps
      q.guestOps += after.guest.ops - before.guest.ops
    }
    return q
  }
  const key = policies.indexOf(provider)
  if (key < 0) throw RangeError('unknown policy provider')
  if (natural(bytes) > 13104 || natural(audit) > 4096) throw RangeError('batch size outside deployment')
  const run = installedQuote ??= loadQuote()
  const field = i => run(key, bytes, audit, i) >>> 0
  const budget = i => ({steps:field(i), cells:field(i+1), frames:field(i+2)})
  return {source:budget(0), owner:budget(3), calls:field(6), guestOps:field(7)}
}

const axes = ['steps','cells','frames']

function shortfall(grant, quote) {
  for (const role of ['source','owner']) {
    for (const k of axes) {
      if (natural(grant[role][k]) < quote[role][k]) return role + '.' + k
    }
  }
  for (const key of ['calls','guestOps']) if (natural(grant[key]) < quote[key]) return key
  return null
}

// First certify each binary against the deployment limits. Among
// affordable requests choose the smallest guest ceiling, breaking
// ties in the same order as selectPolicy. No payload is needed.
export function planBatch(bytes, audit, grant, target = {}) {
  let best = null
  for (const provider of fittingPolicies(target)) {
    const quote = quoteBatch(bytes, audit, provider)
    if (shortfall(grant, quote) === null && (!best || quote.guestOps < best.quote.guestOps)) {
      best = {provider, quote}
    }
  }
  return best
}

// Charge a stage's full quote when attempted. An unvisited stage costs
// nothing. The actual number of guest instructions can be lower.
function reservations(stages) {
  const source = {steps:0, cells:0, frames:0}
  let guestOps = 0
  for (const s of stages) {
    source.steps += s.source.steps
    source.cells = Math.max(source.cells, s.source.cells)
    source.frames = Math.max(source.frames, s.source.frames)
    guestOps += s.guest.ops
  }
  return {source, guestOps}
}

export function openFunded(initial = [], provider = 'original') {
  const worker = openBatch(initial, null, provider)
  let d = worker.read().length, busy = false
  function execute(partial) {
    return function(request, grant, publish = () => true) {
      if (busy) throw Error('cannot reenter a funded batch')
      busy = true
      try {
        const bytes = request.bytes, length = bytes.length, quote = quoteBatch(length, d, provider)
        let withheld = 0
        if (partial && length <= 2560) {
          const {steps, cells, frames} = grant.owner
          const owner = responseOwner(length, d, {steps, cells, frames})
          if (!owner) return {reason:'unfunded', short:'owner', quote, spent:0}
          withheld = cells-owner.cells
          quote.owner = owner
          // Validate against the same offer the solver saw.
          grant = {source:grant.source, owner:{steps, cells, frames}, calls:grant.calls, guestOps:grant.guestOps}
        }
        const short = shortfall(grant, quote)
        if (short) return {reason:'unfunded', short, quote, spent:0}
        // Copy exactly the priced extent, even if the caller's array
        // later grows. The driver still checks that each value is a byte.
        const input = Array.from({length}, (_, i) => bytes[i])
        const receipt = worker.run({
          bytes:input, control:request.control, limits:length > 2560 ? undefined : request.limits,
          calls:quote.calls, owner:axes.map(k => quote.owner[k])
        }, publish)
        d = receipt.compactedCapacity
        const reserved = reservations(receipt.stages)
        if (receipt.spent > quote.calls || reserved.guestOps > quote.guestOps ||
            axes.some(k => reserved.source[k] > quote.source[k]) ||
            ['denied','owner-denied','quota'].includes(receipt.reason) ||
            (!partial && receipt.reason === 'space')) {
          throw Error('receipt exceeds batch reservation')
        }
        return partial ? {...receipt, quote, reserved, withheld} : {...receipt, quote, reserved}
      } finally { busy = false }
    }
  }
  return {
    read:worker.read,
    quote:bytes => quoteBatch(bytes, d, provider),
    run:execute(false),
    respond:execute(true)
  }
}
