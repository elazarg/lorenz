// Independent model of a policy after its grant has been admitted.
// Summing at most 256 unsigned words is exact in a JavaScript Number.
export const MAX = 0xffffffff
export const abort = 'abort'
export const costLimit = m => 192*m*m + 512*m + 512

export function price(n) {
  const m = Math.floor(n / 2)
  return [32*m*m + 84*m + 37, n + 6*m, 1, m + 1]
}

export function model({batch, control, calls, lookup, reply}) {
  const queries = [], attempts = []
  const finish = (status, sent = null) => ({status, sent, queries, attempts})
  if (batch.length % 2) return finish(1)
  const rows = new Map()
  let sum = 0
  for (let i = 0; i < batch.length; i += 2) {
    const id = batch[i], amount = batch[i+1]
    if (!amount) return finish(1)
    sum += amount
    rows.set(id, (rows.get(id) ?? 0) + amount)
  }
  if (sum !== control) return finish(1)

  const payload = []
  let valid = true
  for (const [id,amount] of rows) {
    if (queries.length === calls) return finish(2)
    const value = lookup(id)
    queries.push([id,value])
    if (value === abort) return finish(null)
    if (value === null) return finish(5)
    if (value < amount) valid = false
    payload.push(id, amount, value - amount)
  }
  if (!valid) return finish(1)
  if (queries.length === calls) return finish(2)
  attempts.push(reply)
  return finish(reply === abort ? null : reply ? 4 : 3, payload)
}

const ample = () => MAX
function request(batch, control, calls = 257, lookup = ample, reply = true) {
  return {batch, control, calls, lookup, reply}
}

const full = key => request(Array.from({length:256}, (_,i) => [key(i),1]).flat(),256)
export const workloads = {
  sample: request([501,2500,733,1200,501,700],4400,4,id => id === 501 ? 3500 : 1200),
  one: full(() => 0),
  alternating: full(i => i % 2),
  grouped: full(i => Math.floor(i / 128)),
  cycling: full(i => i % 16),
  distinct: full(i => i)
}

export function* requests() {
  yield* Object.values(workloads)
  // Reuse an instance through large, short, empty and incomplete requests.
  for (const [xs,total] of [
    [[],0], [[],1], [[0],0], [[0,0],0], [[MAX,1],1], [[0,MAX],MAX],
    [[0,MAX,1,1],0], [[1,MAX,1,2],1], [[MAX,MAX-1,MAX,1],MAX],
    [[0,1,MAX,4,0,2],7], [[0,1,MAX,4,0,0],5], [[MAX,3,0,2,MAX,1],6],
    [[501,2500,733,1200,501,700],4399], [[0,1,2],1], [[0,1,1,1,0,1],3]
  ]) {
    for (const calls of [0,1,2,3,MAX]) {
      for (const send of [true,false,abort]) yield request(xs,total,calls,ample,send)
    }
  }
  const three = [3,2,7,4,3,3,1,1]
  for (const absent of [3,7,1]) {
    for (const value of [0,1,4,5,null,abort]) {
      for (const calls of [0,1,2,3,4]) {
        yield request(three,10,calls,id => id === absent ? value : 5)
      }
    }
  }
  yield request(three,10,4,id => id === 3 ? 0 : id === 7 ? 10 : null)
  yield request(three,10,4,id => id === 3 ? 0 : id === 7 ? 10 : abort)
  yield request([1,4,2,1,3,7,4,2],14,5,id => 2*id+1)
  // Shift the machine-word boundaries of a repeat mask or cached index.
  for (const m of [1,2,3,4,7,8,15,16,31,32,33,63,64,65,127,128,129,255,256]) {
    const prefix = Array.from({length:m},(_,i) => [i,1]).flat()
    yield request(prefix,m)
    for (const id of [0,1,MAX,m-1]) {
      const changed = prefix.slice()
      changed[2*m-2] = id
      yield request(changed,m)
    }
    yield request([...prefix.slice(0,-1),0],m-1)
    yield request(prefix.slice(0,-1),m)
  }

  let state = 0x531cc8e
  function word() {
    state ^= state << 13
    state ^= state >>> 17
    state ^= state << 5
    return state >>> 0
  }
  for (let i = 0; i < 512; i++) {
    const m = i % 32 === 0 ? 256 : word() % 41
    const keys = Array.from({length:1 + word() % (m + 1)},word)
    const batch = []
    let sum = 0
    for (let j = 0; j < m; j++) {
      const amount = 1 + word() % 65536
      batch.push(keys[word() % keys.length], amount)
      sum += amount
    }
    const stop = keys[word() % keys.length]
    const value = [null,abort,0,65536,sum,MAX][word()%6]
    const calls = i % 3 ? m+1 : word() % (m+1)
    const reply = [true,true,true,false,abort][word()%5]
    if (m && !(i%11)) batch[batch.length-1] = 0
    yield request(batch, sum + Number(!(i%13)), calls, k => k === stop ? value : MAX, reply)
  }
}
