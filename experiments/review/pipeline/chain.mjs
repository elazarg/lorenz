// Run either two ordinary plugins or the single hand-fused control.
import { existsSync, readFileSync, unlinkSync, writeFileSync } from 'node:fs'
import { load } from '../../../tools/plugin.mjs'

const [destination, ...files] = process.argv.slice(2)
if (existsSync(destination)) throw Error("expected a fresh test destination")
const [start, finish] = files.map(file => load(readFileSync(file)))

function request([wire, policy, control, credits, occupied, grant]) {
  const n = wire.length, p = policy.length
  const decode = [8*n + 11, 2*n, 1]
  const payout = [21*n*n + 10*n*p + 37*n + 31, 2*n + p, 1]
  // Count staging from the original arrays, including reads before a denial.
  const reads = [0, 0], events = []
  const [input, table] = [wire, policy].map((xs, i) => new Proxy(xs, {
    get(a, key) {
      if (key !== 'length') reads[i]++
      return a[key]
    }
  }))
  function write(words) {
    events.push(['report', words])
    try {
      writeFileSync(destination, JSON.stringify(words), {flag: 'wx'})
      return true
    } catch (e) {
      if (e.code !== 'EEXIST') throw e
      return false
    }
  }

  function run() {
    if (!finish) return start([input, table], [...grant, credits, control], write)
    // The host enforces the shared limit and reserves both passes before staging.
    if (n > 512 || p > 512 || grant[0] < decode[0] + payout[0] ||
        grant[1] < decode[1] || grant[1] < payout[1] || !grant[2]) {
      return {status: 0, remaining: credits}
    }
    const frame = start(input, [...decode, credits], words => {
      events.push(['batch', words])
      return true
    })
    if (frame.status !== 4) return frame
    return finish([frame.sent, table], [...payout, frame.remaining, control], write)
  }

  if (occupied) writeFileSync(destination, '"old"', {flag: 'wx'})
  const {status, remaining} = run()
  const effect = existsSync(destination) ? JSON.parse(readFileSync(destination, 'utf8')) : null
  if (effect !== null) unlinkSync(destination)
  return [status, credits - remaining, reads, events, effect]
}

console.log(JSON.stringify(JSON.parse(readFileSync(0, 'utf8')).map(request)))
