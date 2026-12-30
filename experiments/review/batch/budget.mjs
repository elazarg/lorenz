// Reserve for a complete request before touching the bytes or taking the
// policy snapshot. The ordinary driver also supports smaller, staged grants.
import {openBatch, policies, fittingPolicies} from './driver.mjs'

function natural(n) {
  if (!Number.isSafeInteger(n) || n < 0) throw RangeError('expected a nonnegative integer')
  return n
}

// See Proofs/BatchBudget.lean. The policy step reserve uses the published
// handoff width. Actual calls and the final append use complete pairs.
export function quoteBatch(bytes, audit = 0, provider = 'original') {
  if (!policies.includes(provider)) throw RangeError('unknown policy provider')
  const fast = provider === 'fast', rows = provider === 'rows'
  if (natural(bytes) > 13104 || natural(audit) > 4096) throw RangeError('batch size outside deployment')
  // Even a five-byte encoding of every allowed word ends by byte
  // 2,560. A longer message can reach only the decoder.
  if (bytes > 2560) return {
    source:{steps:42*bytes+13, cells:2*bytes, frames:1},
    owner:{steps:0, cells:0, frames:0},
    calls:1, guestOps:58*bytes+49
  }
  const n = Math.min(512, bytes), keys = Math.floor(n/2), report = 3*keys
  const policy = rows ? (32*keys + 84)*keys + 37
                      : n*((fast ? 13 : 21)*n+48) + 41 + 4*Math.min(256, Math.floor(2*n/3))
  const source = {
    steps:42*bytes + 13 + policy + 3*report + 170,
    cells:Math.max(2*bytes, rows ? n+6*keys : 5*n, 2*report+8),
    frames:1
  }
  // A report too long for the audit never reaches the owning procedure.
  const d = audit, t = Math.min(report, 4096-d)
  const grow = t === 0 ? 0 : Math.max(d+t, 2*d)
  const owner = {steps:t === 0 ? d+12 : 2*d+8*t+12, cells:d+t+2+grow, frames:2}
  // The deployment can append 4,096 words, but the grouped report
  // has at most 768. Use the reachable lengths for all three ceilings.
  const policyOps = rows ? 51*keys*keys + 212*keys + 172
                         : (fast ? 30 : 34)*n*n + 123*n + 148 + 31*Math.min(256, Math.floor(2*n/3))
  const guestOps = 58*bytes+49 + policyOps + 23*report+362
  return {source, owner, calls:keys+3, guestOps}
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
  return {
    read:worker.read,
    quote:bytes => quoteBatch(bytes, d, provider),
    run(request, grant, publish = () => true) {
      if (busy) throw Error('cannot reenter a funded batch')
      busy = true
      try {
        const bytes = request.bytes, length = bytes.length, quote = quoteBatch(length, d, provider)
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
            ['denied','owner-denied','space','quota'].includes(receipt.reason)) {
          throw Error('receipt exceeds batch reservation')
        }
        return {...receipt, quote, reserved}
      } finally { busy = false }
    }
  }
}
