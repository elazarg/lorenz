// Reference semantics and replay inputs. Kept outside the author kits.
export const MAX = 0xffffffff
export const capacity = {frame:4096, warehouse:9600}

export function grant(task,n,h) {
  if (task === 'frame') return [8*n + 11,2*n,1]
  const rows = Math.floor(n/3)
  return [(11*h + 64)*rows + 16*h + 36,n + h + 2*rows,1]
}

// Require the exact suffix, then decode just the preceding payload.
function frame(wire) {
  const end = wire.length - 2
  if (wire[end] !== 0 || wire[end+1] !== 1) return null
  const out = []
  for (let i = 0; i < end; i++) {
    if (!wire[i] && (++i === end || wire[i] !== 0)) return null
    out.push(wire[i])
  }
  return out
}

function warehouse(bins,holds,level) {
  const sku = x => x >= 1 && x <= 65535
  if (bins.length % 3 || level > 65535 || !holds.every(sku)) return null
  const blocked = new Set(holds), out = []
  for (let i = 0; i < bins.length; i += 3) {
    const id = bins[i], stock = bins[i+1], reserved = bins[i+2]
    if (!sku(id) || stock > 65535 || reserved > stock) return null
    const needed = level + reserved - stock
    if (needed > 0 && !blocked.has(id)) out.push(id,needed)
  }
  return out
}

function generator(seed) {
  return n => {
    seed ^= seed << 13
    seed ^= seed >>> 17
    seed ^= seed << 5
    return Math.floor((seed >>> 0) * n / 2**32)
  }
}

function* frames() {
  yield [[42,0,0,7,0,1]]
  yield [[MAX,1,0,0,0x80000000,0,1]]
  // All strings up through six words over the three escape classes.
  for (let n = 0; n <= 6; ++n) {
    for (let j = 0; j < 3**n; ++j)
      yield [Array.from({length:n},(_,i) => Math.floor(j / 3**i) % 3)]
  }
  const prefix = Array(4094).fill(0)
  for (const suffix of [[0,1],[0,0],[0,MAX],[1,0]]) yield [prefix.concat(suffix)]
  yield [[0,1,...prefix]]
  const pick = generator(0x82e1c)
  for (let k = 0; k < 128; k++) {
    const data = []
    for (let j = pick(128); j; --j) {
      if (pick(3)) data.push(1 + pick(MAX))
      else data.push(0,0)
    }
    yield [data.concat(0,1)]
    yield [data.concat(0,2 + pick(MAX-1))]
  }
}

function* orders() {
  const repeated = [8,5,4,6,7,3,8,1,1,3,4,1]
  const holds = Array(128).fill(1)
  const full = Array.from({length:3200},() => [65535,65535,65535]).flat()
  yield* [
    [[3,4,1,5,2,2],[3],5], [[],[],0], [[],[65535],65535], [[],[0],0],
    [[],[],65536], [[1,0,0],[],1], [[7,5,2],[],3], [[65535,65535,0],[],65535],
    [repeated,[],4], [repeated,[6,3,6],5], [repeated,[1,2,8],3],
    [[0,0,0],[],1], [[65536,1,0],[],1], [[1,65536,1],[],0],
    [[9,1,0,7,2,3],[7],3], [[1,0,MAX],[],0], [[2,7,0],[2,MAX],0],
    [[2,0,0,1],[],1], [[2,0,0,1,2],[],1],
    [full,holds,65535], [full,[65535,...holds.slice(1)],65535],
    [full,[...holds.slice(1),65535],65535], [full,[...holds.slice(1),0],0],
    [[...full.slice(0,-1),65536],holds,65535],
  ]
  for (let h = 0; h <= 128; ++h) yield [repeated,holds.slice(0,h),6]
  const pick = generator(0x15f389b2)
  for (let i = 0; i < 128; i++) {
    const bins = [], level = pick(65536)
    for (let j = 1 + pick(140); j; --j) {
      const stock = pick(65536)
      bins.push(1 + pick(48),stock,pick(stock+1))
    }
    const blocked = Array.from({length:pick(65)},() => 1 + pick(48))
    yield [bins,blocked,level]
    yield [bins,blocked.slice().reverse().concat(blocked),level]
    const bad = bins.slice(), at = 3*pick(bins.length/3)
    if (i%5 === 0) bad[at] = 0
    if (i%5 === 1) bad[at+1] = MAX
    if (i%5 === 2) bad[at+2] = bad[at+1] + 1
    yield [bad,i%5 === 3 ? blocked.concat(65536) : blocked,i%5 === 4 ? MAX : level]
  }
}

// One funded probe and all applicable one-unit grant shortages at every n.
// The second length is sampled, with every legal value represented.
export function* requests(task) {
  const isFrame = task === 'frame', model = isFrame ? frame : warehouse
  function funded(words,holds=[],level=0) {
    const n = words.length, h = holds.length
    return {n,h,level,words,holds,grant:grant(task,n,h),out:model(words,holds,level),
      calls:1,reply:1}
  }
  function denied(n,h,amount) {
    return {n,h,level:MAX,grant:amount,calls:MAX,reply:1}
  }
  for (const args of (isFrame ? frames() : orders())) {
    const req = funded(...args)
    yield req
    yield {...req,reply:0}
    yield {...req,calls:0}
    yield {...req,grant:[MAX,MAX,MAX],calls:MAX,reply:MAX}
  }
  const max = capacity[task], data = Array(max).fill(isFrame ? MAX : 1)
  for (let n = 0; n <= max; ++n) {
    const words = data.slice(0,n)
    if (isFrame && n >= 2) {
      words[n-2] = 0
      words[n-1] = 1
    }
    yield funded(words,[],1)
    const h = isFrame ? 0 : n % 129
    const amount = grant(task,n,h)
    for (let i = 0; i < 3; i++) {
      if (amount[i]) yield denied(n,h,amount.map((x,j) => i === j ? x-1 : x))
    }
  }
  if (!isFrame) {
    for (const h of [129,MAX]) {
      for (const n of [0,1,3,max]) yield denied(n,h,[MAX,MAX,MAX])
    }
  }
  // No ceiling table entry exists for these extra bare-module probes.
  for (const n of [max+1,65536,MAX]) yield denied(n,0,[MAX,MAX,MAX])
}
