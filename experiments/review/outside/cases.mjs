// Each request has an independent expected result. All lengths are bytes.
import assert from 'node:assert/strict'
import {crc32} from 'node:zlib'
import {isUtf8} from 'node:buffer'

export const tasks = ['adler','crc','length','valid','request','response',
  'json_array','compress','find','bounded']
export const lengths = [64,128,256,512,1024,2048,4096]

function adler(input) {
  let a=1, b=0
  for (const v of input) {
    a = (a+v) % 65521
    b = (b+a) % 65521
  }
  return b*65536 + a
}

function unpack(bytes,n) {
  const out = []
  let i = 0
  function length(value) {
    if (value === 15) {
      let x
      do {
        assert(i < bytes.length)
        x = bytes[i++]
        value += x
      } while (x === 255)
    }
    return value
  }
  while (i < bytes.length) {
    const token = bytes[i++], literal = length(token >>> 4)
    assert(i + literal <= bytes.length && out.length + literal <= n)
    for (let k = 0; k < literal; ++k) out.push(bytes[i++])
    if (i === bytes.length) break
    const back = bytes.readUInt16LE(i)
    i += 2
    assert(back >= 1 && back <= out.length)
    const count = length(token & 15) + 4
    assert(out.length + count <= n)
    for (let k = 0; k < count; ++k) out.push(out[out.length - back])
  }
  return Buffer.from(out)
}

export function make(task,n,v) {
  let input, expected
  if (task === 'length' || task === 'valid') {
    const glyph = ['q','π','雪','w','🎻','é'][v]
    const m = Math.floor(n / Buffer.byteLength(glyph))
    input = Buffer.from(glyph.repeat(m) + 'x'.repeat(n % Buffer.byteLength(glyph)))
    if (task === 'valid') {
      if (v === 2 || v === 5) input[v === 2 ? 0 : n-1] = 255
      expected = Number(isUtf8(input))
    } else {
      expected = Array.from(input.toString('utf8')).length
    }
  } else if (task === 'request' || task === 'response') {
    const start = task === 'request' ? 'GET / HTTP/1.1\r\n' : 'HTTP/1.1 200 OK\r\n'
    const count = Math.min(Math.floor((n - start.length - 12) / 6), [1,6,2,3,14,40][v])
    const prefix = start + 'X: y\r\n'.repeat(count) + 'Z: '
    input = Buffer.from(prefix + String.fromCharCode(97+v).repeat(n - prefix.length - 4) + '\r\n\r\n')
    expected = count + 1
  } else if (task === 'json_array') {
    const x = String(10 ** [2,3,0,1,4,5][v])
    const m = Math.floor((n-1) / (x.length + 1))
    const json = '[' + Array(m).fill(x).join(',') + ']'
    input = Buffer.from(json.padEnd(n))
    expected = JSON.parse(json).length + 1
  } else if (task === 'bounded' || task === 'find') {
    input = Buffer.alloc(n,65+v)
    expected = [n/4,n/2,0,n/8,n-1,n][v]
    if (expected < n) input[expected] = task === 'find' ? 255 : 0
  } else {
    let state = n * 19 + v + 1
    input = Buffer.alloc(n)
    for (let i=0; i<n; ++i) {
      state = (Math.imul(1664525,state) + 1013904223) >>> 0
      input[i] = v === 0 ? 0 : v === 2 ? i % 7 : v === 4 && i % 3 ? 9 : state >>> 24
    }
    if (task === 'adler') expected = adler(input)
    else if (task === 'crc') expected = crc32(input)
    else assert.equal(task,'compress')
  }
  assert.equal(input.length,n)
  return {input,check(result) {
    assert(result)
    if (task === 'compress') {
      assert(result.status > 0 && result.data.byteLength === result.status)
      assert.deepEqual(unpack(result.data,n),input)
    } else {
      assert.deepEqual(result,{status:expected,data:null})
    }
  }}
}

export function mixed(items) {
  const out = [...items]
  let seed = 173
  for (let i=out.length-1; i>0; --i) {
    seed = (Math.imul(1664525,seed) + 1013904223) >>> 0
    const j = seed % (i+1)
    const item = out[i]
    out[i] = out[j]
    out[j] = item
  }
  return out
}
