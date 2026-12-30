// LORENZ=.lake/build/bin/lorenz node experiments/review/batch/driver.mjs
// This is host orchestration. Each certificate ends at one plugin boundary.
import {execFileSync, spawnSync} from 'node:child_process'
import {mkdtempSync, readFileSync, rmSync} from 'node:fs'
import {tmpdir} from 'node:os'
import {join} from 'node:path'
import {fileURLToPath, pathToFileURL} from 'node:url'
import {loadCertified, LookupError, PublicationError} from '../../../tools/plugin.mjs'
import {dense, loadOwner} from '../../../tools/owner.mjs'

const upto = 4096
const specs = {
  decode: ['examples/plugins/unvarint.lor', '--byte-input'],
  allowance: ['examples/plugins/allowance.lor'],
  append: ['lib/append.lorlib', '--owner', 'appendAll', '--upto', String(upto)]
}
const axes = ['steps','cells','frames']
const compiled = new Map()
export const policies = Object.freeze(['rows','fast','original'])
const fromRoot = path => fileURLToPath(new URL('../../../' + path, import.meta.url))

function compile(provider) {
  const dir = mkdtempSync(join(tmpdir(), 'lorenz-batch-'))
  try {
    return Object.fromEntries(Object.entries(specs).map(([name, [file, ...options]]) => {
      const src = fromRoot(file)
      if (name === 'allowance' && provider !== 'original') {
        options.push('--replace','examples/plugins/allowance.lorlib',
          'examples/plugins/allowance-' + provider + '.lorlib')
      }
      const flags = options.map(x => x.endsWith('.lorlib') ? fromRoot(x) : x)
      const wasm = join(dir, name + '.wasm')
      execFileSync(process.env.LORENZ || 'lorenz', ['compile', src, wasm, ...flags])
      return [name, {src, bytes:readFileSync(wasm), flags, options}]
    }))
  } finally {
    rmSync(dir, {recursive:true, force:true})
  }
}

// Reuse the compiled bytes across sessions. Each session keeps at most
// eight certified instances per stage, keyed by exact input length.
function imagesFor(provider) {
  if (!policies.includes(provider)) throw RangeError('unknown policy provider')
  if (!compiled.has(provider)) compiled.set(provider, compile(provider))
  return compiled.get(provider)
}

// Check candidate bytes in order of increasing worst-case work. The
// roomier implementations can fail a code-size or control-depth limit.
export function* fittingPolicies(limits = {}) {
  const args = []
  for (const [key, value] of Object.entries(limits)) {
    if (!['ops','control','stack','bytes','locals','pages'].includes(key) ||
        !Number.isSafeInteger(value) || value < 0) throw RangeError('invalid policy limit')
    args.push('--' + key, String(value))
  }
  for (const provider of policies) {
    const {src,bytes,flags} = imagesFor(provider).allowance
    const check = spawnSync(process.env.LORENZ || 'lorenz',
      ['certify', src, '-', ...flags, ...args], {input:bytes, encoding:'utf8'})
    if (check.error) throw check.error
    if (check.status === 0) {
      yield provider
      continue
    }
    if (check.status !== 1 || !check.stderr.includes('plugin exceeds target limits')) {
      throw Error(check.stderr.trim() || 'policy certification failed')
    }
  }
}

export function selectPolicy(limits = {}) {
  return fittingPolicies(limits).next().value ?? null
}

function bind(images, name) {
  const {src, bytes, flags} = images[name], cache = new Map()
  return length => {
    if (!cache.has(length)) {
      const run = name === 'append' ? loadOwner(bytes, src, {name:'appendAll', upto, length})
                                    : loadCertified(bytes, src, [length], flags)
      if (cache.size === 8) cache.delete(cache.keys().next().value)
      cache.set(length, run)
    }
    return cache.get(length)
  }
}

function word(x) {
  if (!Number.isInteger(x) || x < 0 || x > 0xffffffff) throw TypeError('expected u32')
  return x
}

// A caller supplies bytes already in memory, a trusted policy Map and
// optional per-stage source caps. Acquisition, compilation, host copies,
// policy snapshots and callback work are outside all guest ceilings.
// The sink must return a synchronous Boolean. A refusal or exception
// preserves the audit, but cannot undo effects performed by the sink.
// Optional test capture. Pass an empty object to receive copies of the
// compiled images and one raw publication (or null) per executed stage.
export function openBatch(initial = [], capture = null, provider = 'original') {
  if (initial.length > upto) throw RangeError('audit too long')
  const images = imagesFor(provider)
  if (capture) {
    capture.packets ??= []
    capture.images ??= Object.fromEntries(Object.entries(images).map(([name, image]) =>
      [name, {source:specs[name][0], flags:[...image.options], bytes:image.bytes.toString('base64')}]))
  }
  const runners = Object.fromEntries(Object.keys(specs).map(name => [name, bind(images, name)]))
  let audit = dense(initial), busy = false

  function execute({bytes, control, limits, calls, owner = [100000,16384,2], caps = {}}, publish) {
    word(control)
    word(calls)
    const logical = Array.from(owner, word)
    if (logical.length !== 3 || typeof publish !== 'function') throw TypeError('invalid owner request')
    const ceilings = {decode:{}, allowance:{}, append:{}}
    for (const [name, cap] of Object.entries(caps)) {
      if (!Object.hasOwn(ceilings, name)) throw Error('unknown stage')
      for (const [key, value] of Object.entries(cap)) {
        if (!axes.includes(key)) throw Error('unknown source cap')
        ceilings[name][key] = word(value)
      }
    }
    const stages = []
    let spent = 0, queries = [], offer = null, handoff = null, regrant = null
    const finish = reason => ({
      reason, spent, remaining:calls-spent, stages, queries, handoff, regrant,
      tag:offer?.tag ?? null, usage:offer?.usage ?? null, capacity:offer?.capacity ?? null,
      compactedCapacity:audit.capacity
    })
    // Count each callback once, including private transfers and refusals.
    // Check the receipt against the observed events before continuing.
    const charge = f => value => {
      if (spent === calls) throw Error('no credit for this callback')
      spent++
      return f(value)
    }
    function stage(name, length, invoke) {
      let run
      try {
        run = runners[name](length)
      } catch (cause) {
        // Earlier calls still count if a new shape fails certification.
        const error = new Error('could not load ' + name, {cause})
        error.receipt = finish('unavailable')
        throw error
      }
      const {source, guest} = run.quote
      const before = spent, grant = {calls:calls-spent}
      for (const k of axes) grant[k] = Math.min(ceilings[name][k] ?? source[k], source[k])
      const short = axes.find(k => grant[k] < source[k])
      let reply
      try {
        reply = invoke(run, grant)
      } catch (error) {
        if (!(error instanceof LookupError || error instanceof PublicationError)) throw error
        reply = error.receipt
      }
      if (reply.spent !== spent-before || reply.remaining !== calls-spent ||
          (reply.status === 0) !== Boolean(short)) throw Error('inconsistent guest receipt')
      if (capture) capture.packets.push(reply.sent?.slice() ?? null)
      stages.push({name, length, source, guest, grant, status:reply.status,
        spent:reply.spent, remaining:reply.remaining,
        reservedSteps:short ? 0 : source.steps, reservedOps:short ? guest.denialOps[short] : guest.ops})
      return reply
    }

    // Later grants are checked only when the preceding result is known.
    // A later rejection cannot restore a credit already used.
    const n = bytes.length
    if (n > 13104) return finish('overflow')
    word(n)
    const args = g => [g.steps,g.cells,g.frames,g.calls]
    const accept = charge(() => true)
    const reasons = {0:'denied', 1:'invalid', 2:'quota', 3:'refused', 4:'accepted', 5:'missing', null:'aborted'}
    const raw = stage('decode', n, (unpack, g) => unpack(bytes, args(g), accept))
    if (raw.status !== 4) return finish(reasons[raw.status])
    if (raw.sent.length > 512) return finish('overflow')
    const policy = new Map(limits)
    const report = stage('allowance', raw.sent.length, (check, g) => check(raw.sent, [...args(g), control], {
      limits:charge(key => policy.has(key) ? policy.get(key) : null), publish:accept
    }))
    queries = report.queries
    if (report.status !== 4) return finish(reasons[report.status])
    const size = report.sent.length, total = audit.length + size
    if (total > upto) return finish('overflow')

    // Both owners must be fresh together. Fresh entry costs (len+3)
    // per owner inside the logical grant. A denied request may stop
    // earlier. Never add this figure to the reported usage.
    handoff = {stagingSteps:total+6, compactedWords:0}
    const result = stage('append', size, (extend, g) =>
      extend([audit,dense(report.sent)], logical, g, charge(proposal => {
        offer = proposal
        return proposal.tag === 'left' && publish(proposal.suffix)
      })))
    if (result.status === 4) {
      // The next batch brings a fresh report. Release spare capacity and
      // restage next time. The original pair's regrant is informational.
      audit = result.owner.compact()
      handoff.compactedWords = audit.length
      regrant = result.regrant
    }
    if (offer?.tag === 'right') return finish('space')
    return finish(result.status === 1 ? 'owner-denied' : reasons[result.status])
  }

  return {
    read: () => audit.read(),
    run(request, publish = () => true) {
      if (busy) throw Error('cannot reenter a batch')
      busy = true
      try { return execute(request, publish) } finally { busy = false }
    }
  }
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const app = openBatch()
  // Canonical ULEB128 pairs (501,300), (17,5), (501,10).
  const batch = {bytes:[245,3,172,2,17,5,245,3,10], control:315,
    limits:new Map([[501,350],[17,5]]), calls:5}
  const sent = [], publish = payload => { sent.push(payload); return true }
  const first = app.run(batch, publish)
  const last = app.run({...batch, bytes:[17,3], control:3}, publish)
  const {stages, capacity, compactedCapacity, handoff, usage, regrant} = last
  console.log({sent, audit:app.read(), spent:[first.spent,last.spent]})
  console.table(stages.map(({name, reservedSteps, reservedOps, spent, remaining}) =>
    ({name, reservedSteps, reservedOps, spent, remaining})))
  console.log({capacity, compactedCapacity, handoff, usage, regrant})
}
