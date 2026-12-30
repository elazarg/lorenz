// Host for certified Lorenz plugins. Check one request with loadCertified
// or one reader's entire length range with installCertified. Use load
// only for bytes already checked by the caller.
import { spawnSync } from 'node:child_process'
import {
  closeSync, constants, fstatSync, openSync, readFileSync, readSync, statSync, writeFileSync
} from 'node:fs'
import { pathToFileURL } from 'node:url'

function receipt(status, {sent, calls, spent, attempts, queries}) {
  const result = {status, sent, spent, remaining: calls - spent}
  if (!attempts) return result
  if (queries) result.queries = Object.freeze(queries)
  return Object.freeze({...result, attempts: Object.freeze(attempts)})
}

// Each attempted call spends a credit, including one that throws.
// For nested calls, the cause may have its own receipt.
class HostError extends Error {
  constructor(operation, cause, state) {
    const debit = state.spent === 1 ? 'one call credit' : state.spent + ' call credits'
    super('host ' + operation + ' failed after spending ' + debit, { cause })
    this.name = new.target.name
    Object.defineProperty(this, 'receipt', {
      value: Object.freeze(receipt(null, state)),
      enumerable: true
    })
  }
}

export class PublicationError extends HostError {
  constructor(cause, sent, calls, attempts, queries) {
    const spent = (attempts?.length ?? 1) + (queries?.length ?? 0)
    super('publication', cause, {sent, calls, spent, attempts, queries})
  }
}

export class LookupError extends HostError {
  constructor(cause, state) { super('lookup', cause, state) }
}

function word(n) {
  if (!Number.isInteger(n) || n < 0 || n > 0xffffffff) throw Error('expected an unsigned 32-bit word')
  return n
}

function sizeBytes(n) {
  const size = []
  while (n >= 128) {
    size.push(128 | (n & 127))
    n >>>= 7
  }
  return [...size, n]
}

// Unchecked load() has no certificate. Extract its admission gates into
// a separate function with no memory or imports before reading input. This
// keeps threshold choices, bit lengths and i32 arithmetic in WebAssembly.
function uncheckedGate(bytes, readers, arity, output, inputBytes, outputBytes, names) {
  let pos = 8, end = bytes.length
  function require(ok) {
    if (!ok) throw Error('unexpected Lorenz plugin header')
  }
  function expect(...pattern) {
    for (const b of pattern) require(pos < end && bytes[pos++] === b)
  }
  function leb(signed = false) {
    let n = 0
    for (let shift = 0; shift < 32; shift += 7) {
      require(pos < end)
      const b = bytes[pos++]
      n += (b & 127) * 2 ** shift
      if (b < 128) return signed && (b & 64) ? n - 2 ** (shift + 7) : n
    }
    throw Error('invalid LEB32 in plugin header')
  }
  function get(i) {
    expect(0x20)
    require(leb() === i)
  }
  function set(i) {
    expect(0x21)
    require(leb() === i)
  }
  function exitIf(status) {
    expect(0x04, 0x40, 0x41)
    require(leb(true) === status)
    expect(0x0f, 0x0b)
  }

  // A saved price and the comparison can both start with local.get.
  // Walk to the first local.set or the unsigned test followed by a void
  // if. For the latter, the first operand must still be the grant itself.
  let workDivisor, constantWork
  function assignment(slots, grant) {
    if (grant === 1) workDivisor = undefined
    const depths = []
    let nodes = 0, branches = 0, firstGet, literal
    while (pos < end) {
      const op = bytes[pos]
      if (op === 0x21 || (op === 0x49 && bytes[pos + 1] === 0x04 && bytes[pos + 2] === 0x40)) break
      const divisor = literal
      literal = undefined
      pos++
      if (op === 0x05) {
        require(branches > 0)
        continue
      }
      if (op === 0x0b) {
        // Keep the test and both arms on the stack until the result-i32 end.
        require(branches > 0 && depths.length >= 3)
        branches--
        depths.push(1 + Math.max(depths.pop(), depths.pop(), depths.pop()))
      } else {
        require(++nodes <= 32768 + 1)  // Kernel.fitsExpr plus a possible grant
        if (op === 0x04) {
          expect(0x7f)
          branches++
          require(depths.length > 0 && branches < 512)
        } else if (op === 0x20 || op === 0x41) {
          if (op === 0x20) {
            const slot = leb()
            require(slot < slots)
            if (nodes === 1) firstGet = slot
          } else literal = leb(true)
          depths.push(1)
        } else {
          // i32.const is signed LEB. div_u treats every nonzero i32
          // literal as a positive stride, including those above 2^31-1.
          const divide = op === 0x6e && divisor >= -(2 ** 31) && divisor < 2 ** 31 && divisor !== 0
          require((op === 0x49 || op === 0x6a || op === 0x6c || divide) && depths.length >= 2)
          if (divide && grant === 1) workDivisor = divisor >>> 0
          depths.push(1 + Math.max(depths.pop(), depths.pop()))
        }
      }
      require(depths.at(-1) <= 512)
    }
    const save = bytes[pos] === 0x21
    require(!branches && depths.length === (save ? 1 : 2))
    if (save) require(nodes <= 32768)
    else require(firstGet === grant && depths[0] === 1)
    if (grant === 1 && !save) constantWork = nodes === 2 && literal !== undefined
    return save
  }

  function section(id) {
    expect(id)
    const n = leb()
    return pos + n
  }
  function skipName() {
    const n = leb()
    pos += n
  }

  // Publication imports use type zero. Only the final import can take
  // one key and return a word and a presence flag.
  function fields() {
    const n = leb()
    for (let i = 0; i < n; i++) expect(0x7f)
    return n
  }
  const typesEnd = section(1)
  const replies = new Set()
  const typeCount = leb()
  for (let i = 0; i < typeCount; i++) {
    expect(0x60)
    const params = fields(), results = fields()
    if (i === 0) require(params === 2 && results === 1)
    if (params === 1 && results === 2) replies.add(i)
  }
  require(pos === typesEnd)
  const importsEnd = section(2)
  require(leb() === names.length)
  let typed = false
  for (let i = 0; i < names.length; i++) {
    skipName()
    skipName()
    expect(0)
    const type = leb()
    if (type !== 0) {
      require(i > 0 && i === names.length - 1 && replies.has(type))
      typed = true
    }
  }
  const ports = typed ? names.slice(0, -1) : names
  require(pos === importsEnd && ports.length <= 16)
  const functionsEnd = section(3)
  const count = leb()
  require(count > 0 && count <= functionsEnd - pos)
  const stages = count - 1
  require(!typed || stages >= 2)
  require(!stages || inputBytes === 4)
  pos = functionsEnd
  pos = section(5)
  // A pipeline exports one immutable i32 byte offset. Verify the
  // declaration before using it, including offsets with the high bit set.
  if (stages) {
    const globalEnd = section(6)
    require(leb() === 1)
    expect(0x7f, 0, 0x41)
    const address = leb(true) >>> 0
    expect(0x0b)
    require(pos === globalEnd && output instanceof WebAssembly.Global && (output.value >>> 0) === address)
  } else require(output === undefined)
  const exportsEnd = section(7)
  const exports = leb()
  require(exports === (stages ? 3 : 2))
  for (let i = 0; i < exports; i++) {
    skipName()
    const kind = bytes[pos++]
    require(leb() === (kind === 0 ? names.length : 0))
  }
  require(pos === exportsEnd)
  require(section(10) === bytes.length)
  require(leb() === count)
  const bodySize = leb()
  end = pos + bodySize
  require(stages ? end < bytes.length : end === bytes.length)
  const start = pos
  require(leb() === 1)
  const locals = leb()
  require(arity + locals <= 4096)
  expect(0x7f)
  const top = readers === 1 ? 0 : arity + locals - 1
  if (readers > 1) {
    require(locals > 0)
    get(0)
    set(top)
    for (let i = 1; i < readers; i++) {
      get(top)
      get(4 + i)
      expect(0x49, 0x04, 0x7f)
      get(4 + i)
      expect(0x05)
      get(top)
      expect(0x0b)
      set(top)
    }
  }
  get(top)
  expect(0x41)
  const limit = leb(true)
  require(limit >= 0)
  expect(0x4b)
  // The wrapper checks all external readers here, including those
  // supplied to later stages. Both layouts use 30-bit element indices.
  const shaped = bytes[pos] === 0x20
  const offsets = [0]
  let largest = 0
  for (let i = 0; i < readers; i++) {
    let cap = limit
    if (shaped) {
      get(i === 0 ? 0 : 4 + i)
      expect(0x41)
      cap = leb(true)
      require(cap >= 0)
      expect(0x4b, 0x72)
    }
    largest = Math.max(largest, cap)
    offsets.push(offsets[i] + cap)
  }
  require(largest === limit && offsets[readers] < 2 ** 30)
  exitIf(0)

  // The two groups share one sequence of fresh slots. A direct entry
  // has no assignments and may read the precomputed reader maximum.
  const shared = stages ? locals - (readers === 1 ? 1 : 2) : 0
  require(shared >= 0 && 4 * shared <= end - pos)
  let slots = stages ? arity : arity + locals
  const stop = slots + shared
  for (const grant of [1, 2]) {
    while (assignment(slots, grant)) {
      require(slots < stop)
      set(slots)
      slots++
    }
    expect(0x49)
    exitIf(0)
  }
  require(slots === stop)
  get(3)
  expect(0x45)
  exitIf(0)

  require(pos < end)
  const gateEnd = pos
  // Readers are contiguous. Pad only after the last reserved byte
  // when scratch must begin on a word boundary.
  const inputEnd = inputBytes * offsets[readers]
  const base = Math.ceil(inputEnd / outputBytes) * outputBytes

  // The first helper has returned a length in local arity. Check the
  // whole record shape and one debited query per row, including the
  // exact fields and byte offsets used to read the key and write a value.
  function constant(value) {
    expect(0x41)
    const n = leb(true)
    require(value === undefined || n === value)
    return n
  }
  function index() {
    get(0)
    const field = constant()
    expect(0x6a)
    constant(2)
    expect(0x74)
    return field
  }
  function lookupLoop() {
    get(arity)
    const stride = constant()
    expect(0x70)
    get(arity)
    constant(stride)
    expect(0x6e)
    const limit = constant()
    expect(0x4b, 0x72)
    exitIf(1)
    constant(0)
    set(0)
    expect(0x02, 0x40, 0x03, 0x40)
    get(0)
    get(arity)
    expect(0x46, 0x0d)
    require(leb() === 1)
    get(4)
    expect(0x45)
    exitIf(2)
    get(4)
    constant(1)
    expect(0x6b)
    set(4)
    const slot = index(), key = index()
    expect(0x28)
    require(leb() === 2 && leb() === base)
    expect(0x10)
    require(leb() === ports.length)
    expect(0x45)
    exitIf(5)
    expect(0x36)
    require(leb() === 2 && leb() === base)
    get(0)
    constant(stride)
    expect(0x6a)
    set(0)
    expect(0x0c)
    require(leb() === 0)
    expect(0x0b, 0x0b)
    const spec = {name: names.at(-1), stride, key, slot, limit}
    require(validLookup(spec, ports))
    // The pipeline appends the first handoff's fee after all other
    // stage work. A positive cap and nonunit stride leave the
    // corresponding division last in the steps expression.
    if (limit && stride > 1 && !constantWork) require(workDivisor === stride)
    return spec
  }

  let lookup
  if (stages) {
    // Each helper consumes the previous length, the four grants, then
    // successive external lengths and word parameters in source order.
    const words = 4 + readers
    let nextLength = 5, nextWord = words
    for (let i = 0; i < stages; i++) {
      get(i === 0 ? 0 : arity)
      for (let j = 1; j <= 4; j++) get(j)
      const firstWord = nextWord
      while (bytes[pos] === 0x20) {
        pos++
        const slot = leb()
        if (slot < words) {
          require(nextWord === firstWord && slot === nextLength)
          nextLength++
        } else {
          require(slot === nextWord && nextWord < arity)
          nextWord++
        }
      }
      expect(0x10)
      require(leb() === names.length + 1 + i)
      if (i + 1 < stages) {
        set(arity)
        expect(0x45)
        exitIf(1)
        if (i === 0 && typed) lookup = lookupLoop()
      }
    }
    expect(0x0b)
    require(pos === end && nextLength === words && nextWord === arity)
  }
  // Odd stages write immediately after the inputs. The checker verifies
  // the first buffer's exact width. A shaped pipeline can reserve zero
  // words there, while a scalar pipeline reserves at least one stride.
  const scratch = stages ? output.value >>> 0 : base
  if (stages && stages % 2 === 0) {
    const minimum = shaped ? base : base + 4 * limit
    require(scratch % 4 === 0 && scratch >= minimum)
  } else require(scratch === base)

  // Keep the gate bytes packed. A long pipeline can have many prices.
  const types = [1, 0x60, ...sizeBytes(arity), ...Array(arity).fill(0x7f), 1, 0x7f]
  const gates = bytes.subarray(start, gateEnd)
  const success = [0x41, 1, 0x0b]
  const length = gates.length + success.length
  const code = [1, ...sizeBytes(length)]
  const header = [
    ...bytes.subarray(0, 8), 1, ...sizeBytes(types.length), ...types, 3, 2, 1, 0,
    7, 6, 1, 2, 0x6f, 0x6b, 0, 0, // export function 0 as "ok"
    10, ...sizeBytes(code.length + length), ...code
  ]
  const packed = new Uint8Array(header.length + length)
  packed.set(header)
  packed.set(gates, header.length)
  packed.set(success, header.length + gates.length)
  const module = new WebAssembly.Module(packed)
  return { readerOffsets: offsets.map(n => inputBytes * n), scratch, ports, lookup,
           admitted: new WebAssembly.Instance(module).exports.ok }
}

// Admission counts elements. File width and guest storage width can differ.
function fileLength({ path, width }) {
  const info = statSync(path)
  if (!info.isFile()) throw Error('expected a regular plugin input file')
  if (info.size % width) throw Error('u32le plugin input byte length must be a multiple of 4')
  return word(info.size / width)
}

const chunkSize = 65536

// After admission, bound reads by the original size and probe for EOF.
// Copy matching representations directly, even when a short read splits
// a little-endian word. Expand bytes for an ordinary word plugin.
function stageFile(view, offset, { path, width }, length, inputBytes) {
  if (width > inputBytes) throw Error('--u32le is unsupported for byte readers. Use --bytes')
  const fd = openSync(path, constants.O_RDONLY | constants.O_NONBLOCK)
  try {
    const bytes = length * width
    const changed = 'plugin input length changed or read was incomplete'
    const info = fstatSync(fd)
    if (!info.isFile()) throw Error('expected a regular plugin input file')
    if (info.size !== bytes) throw Error(changed)
    const buffer = Buffer.allocUnsafe(Math.min(bytes + 1, chunkSize))
    let left = bytes
    while (true) {
      const n = readSync(fd, buffer, 0, Math.min(left + 1, buffer.length), null)
      if (n === 0 && left === 0 && fstatSync(fd).size === bytes) return
      if (n === 0 || n > left) throw Error(changed)
      if (width === inputBytes) {
        new Uint8Array(view.buffer, view.byteOffset + offset, n).set(buffer.subarray(0, n))
        offset += n
      } else {
        for (let i = 0; i < n; i++) view.setUint32(offset + 4 * i, buffer[i], true)
        offset += 4 * n
      }
      left -= n
    }
  } finally {
    closeSync(fd)
  }
}

// A failed write may have already created a partial file. Named ports
// must abort delivery. The original single sink reports a refusal.
function writePayload(path, width, payload, named) {
  if (width === 1 && payload.some(x => x > 255)) return false
  try {
    const buffer = Buffer.allocUnsafe(Math.min(payload.length * width, chunkSize))
    const fd = openSync(path, 'wx')
    try {
      let pos = 0
      while (pos < payload.length) {
        const count = Math.min(payload.length - pos, buffer.length / width)
        for (let i = 0; i < count; i++) {
          if (width === 4) buffer.writeUInt32LE(payload[pos + i], 4 * i)
          else buffer[i] = payload[pos + i]
        }
        writeFileSync(fd, buffer.subarray(0, count * width))
        pos += count
      }
      return true
    } finally {
      closeSync(fd)
    }
  } catch (error) {
    if (named) throw error
    return false
  }
}

function requestedWords(options) {
  const at = options.indexOf('--words')
  if (at < 0) return null
  if (at !== options.lastIndexOf('--words')) throw Error('duplicate --words')
  const csv = options[at + 1]
  if (csv === undefined) throw Error('missing argument after --words')
  // --words requires a nonempty CLI.parseArray. Match CLI.parseWord,
  // including its digit bound and allowance for leading zeroes.
  if (csv.length > 11 * 4096) throw Error('--words CSV exceeds the input size limit')
  const values = csv.split(',')
  if (values.length > 4096 || values.some(s => !/^[0-9]{1,10}$/.test(s))) {
    throw Error('expected --words CSV of unsigned decimal words')
  }
  return values.map(s => word(Number(s)))
}

function sameVector(actual, expected) {
  return Array.isArray(actual) && actual.length === expected.length &&
    expected.every((n, i) => n === actual[i])
}

const defaultPorts = ['publish']
function validPorts(names, max = 16) {
  return Array.isArray(names) && names.length > 0 && names.length <= max &&
    names.every(name => typeof name === 'string' && /^[A-Za-z_][A-Za-z_0-9]*$/.test(name)) &&
    new Set(names).size === names.length
}

const lookupFields = ['name', 'stride', 'key', 'slot', 'limit']
function validLookup(spec, ports) {
  if (!spec || Object.keys(spec).length !== lookupFields.length) return false
  const {name, stride, key, slot, limit} = spec
  return validPorts([name]) && !ports.includes(name) &&
    [stride, key, slot, limit].every(x => Number.isInteger(x) && x >= 0 && x <= 2 ** 30) &&
    key < stride && slot < stride
}

function sameLookup(a, b) {
  if (a === undefined || b === undefined) return a === b
  return lookupFields.every(k => a[k] === b[k])
}

// Resolve the entire table once, before a reader or an earlier callback
// can change a later destination. Never dispatch through a prototype.
function handlers(ports, table) {
  const keys = table && typeof table === 'object' ? Reflect.ownKeys(table) : []
  if (keys.length !== ports.length || keys.some(k => !ports.includes(k))) {
    throw TypeError('expected exactly these host ports (' + ports.join(', ') + ')')
  }
  return ports.map(name => {
    const f = Object.getOwnPropertyDescriptor(table, name)?.value
    if (typeof f !== 'function') throw TypeError('expected an own function for port ' + name)
    return f
  })
}

const guestFields = ['ops', 'frames', 'pages', 'bytes', 'locals', 'stack', 'control']

function optionWord(options, flag) {
  const at = options.indexOf(flag)
  if (at !== options.lastIndexOf(flag)) throw Error('duplicate ' + flag)
  return at < 0 ? undefined : parse(options[at + 1])
}

// An extension reads src. Its other input is just a length, preceded
// by the source spare and followed by the destination spare on resume.
function checkOwnerWords(quote, words) {
  const limit = quote.ownerLimit, spare = quote.ownerMaxSpare
  if (limit !== undefined && words[spare === undefined ? 3 : 4] > limit) {
    throw Error('destination length exceeds the certified owner limit')
  }
  if (spare !== undefined && (words[3] > spare || (limit !== undefined && words[5] > spare))) {
    throw Error('owner spare exceeds the certified resume limit')
  }
}

const limits = ['steps', 'cells', 'frames']
const natural = n => Number.isSafeInteger(n) && n >= 0
const fields = (obj, names) => names.every(k => natural(obj?.[k]))

function validCalls(quote, calls) {
  const ports = (quote.ports ?? defaultPorts).length
  return calls >= ports && calls <= ports + (quote.lookup?.limit ?? 0)
}

// A certified request binds all lengths and every scalar used in a price.
// Its three thresholds decide admission. Call credit is checked later.
function funded({steps, cells, frames}, grant) {
  return steps <= grant[0] && cells <= grant[1] && frames <= grant[2]
}

// Each interval is reserved for one reader. The final byte boundary
// excludes any alignment padding and intermediate stage buffers.
function validLayout({lengths, layout, guest}, inputBytes, outputBytes) {
  const {readerOffsets: offsets, scratch} = layout ?? {}
  if (!Array.isArray(offsets) || offsets.length !== lengths.length + 1 ||
      offsets[0] !== 0 || !offsets.every(n => natural(n) && n % inputBytes === 0) ||
      !lengths.every((n, i) => inputBytes * n <= offsets[i + 1] - offsets[i]) ||
      !natural(scratch) || scratch % outputBytes || guest.pages > 65536 ||
      scratch > guest.pages * 65536) return false
  const base = Math.ceil(offsets.at(-1) / outputBytes) * outputBytes
  return guest.frames === 1 ? scratch === base : guest.frames === 2 && scratch >= base
}

function certifiedGate(quote, services, {memory, scratch}) {
  const {ports = defaultPorts, lookup, layout, guest} = quote
  if (!sameVector(services, lookup ? [...ports, lookup.name] : ports)) {
    throw Error('certified ports differ from the plugin imports')
  }
  if (memory.buffer.byteLength !== guest.pages * 65536 ||
      (guest.frames === 1 ? scratch !== undefined :
        !(scratch instanceof WebAssembly.Global) || (scratch.value >>> 0) !== layout.scratch)) {
    throw Error('certified layout differs from the plugin exports')
  }
  return {...layout, ports, lookup}
}

function freezeQuote(quote) {
  Object.freeze(quote.layout.readerOffsets)
  Object.freeze(quote.layout)
  Object.freeze(quote.lengths)
  if (quote.ports) Object.freeze(quote.ports)
  if (quote.lookup) Object.freeze(quote.lookup)
  if (quote.words) Object.freeze(quote.words)
  Object.freeze(quote.source)
  Object.freeze(quote.guest.denialOps)
  Object.freeze(quote.guest)
  return Object.freeze(quote)
}

// The checker emits only fixed keys and natural numbers. Fail closed if
// an older checker is selected or JS cannot represent a bound exactly.
function certify(binary, check, required, table = false) {
  // Interpret precisely the option strings passed to the checker.
  const options = Array.from(check.options, String)
  const words = requestedWords(options)
  const maxSpare = optionWord(options, '--resume')
  const packed = options.includes('--packed'), mixed = options.includes('--byte-input')
  if (packed && mixed) throw Error('choose either --packed or --byte-input')
  const mode = table ? '--quote-table' : '--quote-json'
  const argv = ['certify', check.source, '-', '--lengths', required.join(','), mode, ...options]
  // 65,537 rows of five safe integers, plus the ordinary quote.
  const result = spawnSync(process.env.LORENZ || 'lorenz', argv, {
    input: binary, encoding: 'utf8', maxBuffer: (table ? 8 : 1) * 1024 * 1024
  })
  if (result.error) throw result.error
  if (result.status !== 0) throw Error(result.stderr.trim() || 'plugin certification failed')
  let report
  try {
    report = JSON.parse(result.stdout)
  } catch {
    throw Error('expected a certified plugin quote')
  }
  const quote = table ? report?.base : report
  const schema = words === null ? 'lorenz.plugin.v1' : 'lorenz.plugin.v2'
  if (quote?.schema !== schema || !sameVector(quote.lengths, required) || !natural(quote.wordCount) ||
      quote.elementBytes !== (packed ? 1 : undefined) ||
      quote.inputElementBytes !== (mixed ? 1 : undefined) ||
      quote.outputElementBytes !== (mixed ? 4 : undefined) ||
      (words === null ? quote.words !== undefined : !sameVector(quote.words, words)) ||
      (quote.ports !== undefined && (!validPorts(quote.ports) || sameVector(quote.ports, defaultPorts))) ||
      !fields(quote.source, [...limits, 'calls']) ||
      !fields(quote.guest, guestFields) ||
      quote.guest.bytes !== binary.length || !fields(quote.guest.denialOps, limits)) {
    throw Error('invalid or unrepresentable certified plugin quote')
  }
  if (!validLayout(quote, packed || mixed ? 1 : 4, packed ? 1 : 4)) {
    throw Error('invalid certified layout for the requested element size')
  }
  const ports = quote.ports ?? defaultPorts
  if ((quote.lookup !== undefined && (!validLookup(quote.lookup, ports) || packed || mixed ||
       Object.hasOwn(quote, 'ownerABI'))) ||
      !validCalls(quote, quote.source.calls)) {
    throw Error('invalid certified plugin lookup or call allowance')
  }
  if (quote.ownerMaxSpare !== maxSpare || (maxSpare !== undefined && !Object.hasOwn(quote, 'ownerABI'))) {
    throw Error('invalid owner resume certificate')
  }
  const extend = quote.ownerABI === 'extend-v1'
  if (extend || quote.ownerLimit !== undefined) {
    const limit = optionWord(options, '--upto')
    if (!extend || limit === undefined || quote.ownerLimit !== limit || required[0] > limit) {
      throw Error('invalid owner limit certificate')
    }
  }
  if (Object.hasOwn(quote, 'ownerABI')) {
    const minimum = maxSpare === undefined ? (extend ? 4 : 3) : (extend ? 6 : 4)
    if (quote.ports || packed || mixed || !options.includes('--owner') || required.length !== 1 ||
        !['append-v1', 'extend-v1', 'rewrite-v1', 'rewrite-v2'].includes(quote.ownerABI) ||
        !Number.isInteger(quote.wordCount) || quote.wordCount < minimum) {
      throw Error('invalid owner certificate')
    }
    if (words) checkOwnerWords(quote, words)
  }
  freezeQuote(quote)
  if (!table) return quote
  if (options.includes('--owner') !== Object.hasOwn(quote, 'ownerABI')) {
    throw Error('invalid owner certificate')
  }
  return validateTable(report, required[0])
}

function validateTable({schema, base, imageOps, rows}, upto) {
  if (schema !== 'lorenz.table.v1' || !natural(imageOps) ||
      !Array.isArray(rows) || rows.length !== upto + 1) {
    throw Error('invalid certified plugin table')
  }
  const denial = Math.max(...limits.map(k => base.guest.denialOps[k]))
  for (let i = 0; i <= upto; i++) {
    const row = rows[i]
    if (!Array.isArray(row) || row.length !== 5 || !row.every(natural) ||
        row[0] > 0xffffffff || row[1] > 0xffffffff || row[2] > 0xffffffff ||
        row[1] < i || !validCalls(base, row[3]) || row[4] < denial || row[4] > imageOps) {
      throw Error('invalid certified plugin table row at length ' + i)
    }
  }
  const {steps, cells, frames, calls} = base.source
  if (!sameVector(rows[upto], [steps, cells, frames, calls, base.guest.ops])) {
    throw Error('last table row differs from the certified quote')
  }
  return {base, rows, guest: Object.freeze({...base.guest, ops: imageOps})}
}

// Bind the certificate to a private copy, before the engine sees any
// module code. The same copy is used for certification and instantiation.
function prepare(bytes, check, table = false) {
  const view = ArrayBuffer.isView(bytes)
    ? new Uint8Array(bytes.buffer, bytes.byteOffset, bytes.byteLength) : new Uint8Array(bytes)
  const binary = check ? new Uint8Array(view) : view
  const required = check && Array.from(check.lengths, word)
  const quote = check && certify(binary, check, required, table)
  return { binary, required, quote }
}

function instantiate({ binary, required, quote, image }) {
  // A unary append needs only the input length. Extensions read the
  // source prefix and never receive the destination contents.
  const keepPrefix = quote && Object.hasOwn(quote, 'ownerABI') && quote.ownerABI === 'append-v1'
  const module = image?.module ?? new WebAssembly.Module(binary)
  const imports = WebAssembly.Module.imports(module)
  const services = imports.map(entry => entry.name)
  if (!validPorts(services, 17) || imports.some(entry => entry.kind !== 'function' || entry.module !== 'lorenz')) {
    throw Error('invalid plugin host ports')
  }
  const names = WebAssembly.Module.exports(module).filter(e => e.kind === 'function')
  const match = names.length === 1 && /^run(Bytes|ByteIn)?([1-9][0-9]*)?$/.exec(names[0].name)
  if (!match || match[2] === '1') throw Error('expected run, runBytes or runByteIn with optional reader count')
  const readers = Number(match[2] ?? 1)
  const inputBytes = match[1] ? 1 : 4
  const outputBytes = match[1] === 'Bytes' ? 1 : 4
  if (quote && (quote.lengths.length !== readers ||
      (quote.inputElementBytes ?? quote.elementBytes ?? 4) !== inputBytes ||
      (quote.outputElementBytes ?? quote.elementBytes ?? 4) !== outputBytes)) {
    throw Error('certified reader count or element size differs from the plugin export')
  }
  let active
  function query(i, raw) {
    if (!active?.queries || i !== ports.length || active.status !== undefined || active.sent !== null ||
        active.spent >= active.calls || active.queries.length >= queryLimit) {
      throw Error('unexpected or unfunded lookup')
    }
    const key = raw >>> 0
    const read = active.callbacks[i]
    active.spent++
    let value
    try {
      value = read(key)
      if (value !== null) value = word(value) >>> 0
      // The proved host is a function of the key. Validate a repeated
      // observation without skipping the call or refunding its credit.
      if (active.snapshot.has(key) && active.snapshot.get(key) !== value) {
        throw Error('lookup changed within the request snapshot')
      }
      active.snapshot.set(key, value)
    } catch (cause) {
      active.queries.push(Object.freeze({key, aborted: true}))
      throw new LookupError(cause, active)
    }
    active.queries.push(Object.freeze({key, value}))
    if (value === null) {
      active.status = 5
      return [0, 0]
    }
    return [value, 1]
  }

  function deliver(i, address, count) {
    if (!active || i !== (active.attempts?.length ?? active.spent) ||
        active.spent >= active.calls || active.status !== undefined) {
      throw Error('unexpected or unfunded publication port')
    }
    const offset = address >>> 0, size = count >>> 0
    const view = new DataView(memory.buffer)
    if (offset !== scratch || offset + outputBytes * size > view.byteLength ||
        active.input + size > active.cells) throw Error('invalid publication interval')
    const payload = outputBytes === 1
      ? Array.from(new Uint8Array(view.buffer, offset, size))
      : Array.from({ length: size }, (_, j) => view.getUint32(offset + 4 * j, true))
    // Give each named sink an independent copy. The receipt always
    // describes the original offer, even when a sink edits its copy.
    if (i === 0) active.sent = Object.freeze(named ? payload.slice() : payload)
    else if (!sameVector(payload, active.sent)) throw Error('publication payload changed between ports')
    const {calls, sent, attempts} = active
    const publish = active.callbacks[i]
    const port = ports[i]
    active.spent++
    let accepted
    try {
      accepted = publish(payload)
      if (typeof accepted !== 'boolean') throw new TypeError('the host must return a synchronous Boolean reply')
    } catch (cause) {
      attempts?.push(Object.freeze({port, accepted: null}))
      throw new PublicationError(cause, sent, calls, attempts, active.queries)
    }
    attempts?.push(Object.freeze({port, accepted}))
    if (accepted) active.status = 4
    else if (i + 1 === ports.length) active.status = 3
    else if (active.spent === calls) active.status = 2
    return Number(accepted)
  }
  const lorenz = Object.fromEntries(services.map((name, i) =>
    [name, (x, n) => n === undefined ? query(i, x) : deliver(i, x, n)]))
  const instance = new WebAssembly.Instance(module, {lorenz})
  const { memory, [match[0]]: run } = instance.exports
  if (readers + 4 > run.length) throw Error('plugin has too few parameters for its readers')
  const params = run.length - readers - 4
  if ((quote?.wordCount !== undefined && quote.wordCount !== params) ||
      (quote?.words && quote.words.length !== params)) {
    throw Error('certified word count differs from the plugin signature')
  }
  const gate = image?.gate ?? (quote
    ? certifiedGate(quote, services, instance.exports)
    : uncheckedGate(binary, readers, run.length, instance.exports.scratch, inputBytes, outputBytes, services))
  const {readerOffsets, scratch, ports, lookup} = gate
  const queryLimit = quote ? quote.source.calls - ports.length : lookup?.limit
  const named = lookup !== undefined || !sameVector(ports, defaultPorts)
  if (scratch > memory.buffer.byteLength) throw Error('plugin input regions exceed memory')

  function invoke(inputs, args, publish = () => true, files = false) {
    if (active) throw Error('cannot reenter this plugin instance')
    active = {}
    try {
      if (!Array.isArray(inputs) || inputs.length !== readers) throw Error(`expected ${readers} input arrays`)
      if (args.length + readers !== run.length) throw Error(`expected ${run.length - readers} arguments after input`)
      const [steps, cells, frames, calls, ...words] = Array.from(
        { length: run.length - readers }, (_, i) => word(args[i]))
      // Check the same snapshot that both admission and execution will use,
      // before asking any reader for its elements or even its length.
      if (quote?.words && !sameVector(words, quote.words)) {
        throw Error('word arguments differ from the certified request')
      }
      if (quote?.ownerABI) checkOwnerWords(quote, words)
      const callbacks = named ? handlers(services, publish) : [publish]
      const attempts = named ? [] : undefined
      const queries = lookup ? [] : undefined
      const sources = Array.from({ length: readers }, (_, i) => inputs[i])
      const lengths = sources.map(input => files ? fileLength(input) : word(input.length))
      if (required && !sameVector(lengths, required)) {
        throw Error('input lengths differ from the certified request')
      }
      const params = [lengths[0], steps, cells, frames, calls, ...lengths.slice(1), ...words]
      const admitted = quote ? funded(quote.source, [steps, cells, frames]) : gate.admitted(...params)
      if (!admitted) {
        if (run(...params) !== 0) throw Error('inconsistent plugin admission')
        return receipt(0, {sent: null, calls, spent: 0, attempts, queries})
      }
      if (!keepPrefix) {
        const view = new DataView(memory.buffer)
        for (let i = 0; i < readers; i++) {
          const offset = readerOffsets[i]
          if (files) stageFile(view, offset, sources[i], lengths[i], inputBytes)
          else {
            const xs = sources[i]
            for (let j = 0; j < lengths[i]; j++) {
              const x = word(xs[j])
              if (inputBytes === 1) {
                if (x > 255) throw Error('expected a byte in plugin input')
                view.setUint8(offset + j, x)
              } else view.setUint32(offset + 4 * j, x, true)
            }
          }
        }
      }
      active = {input: lengths.reduce((a, b) => a + b, 0), cells, calls, callbacks,
                attempts, queries, snapshot: lookup ? new Map() : undefined, spent: 0, sent: null}
      const status = run(...params)
      // A consumer may still reject after every query has succeeded.
      // Exhaustion may also occur before the next query or publication.
      const stopped = status === 1 || (status === 2 && active.spent === calls)
      const valid = active.status === undefined ? active.sent === null && stopped : status === active.status
      if (!valid) throw Error('inconsistent plugin reply')
      return receipt(status, active)
    } finally {
      active = undefined
    }
  }
  return { readers, invoke, quote, ports, lookup, image: { module, gate } }
}

// One reader takes a flat vector as before. Multi-reader plugins take
// one vector per reader, in the order of the stream signature.
// Named ports and lookups take an object with one callback per import.
// A synchronous lookup returns an unsigned word or null for a missing key.
// A throw or malformed reply raises LookupError or PublicationError with
// a receipt for all credits spent by this invocation.
function runner({ readers, invoke, quote }) {
  const run = (input, args, publish) => invoke(readers === 1 ? [input] : input, args, publish)
  if (quote) Object.defineProperty(run, 'quote', { value: quote, enumerable: true })
  return run
}

export function load(bytes) {
  return runner(instantiate(prepare(bytes)))
}

// Certify once and reuse the instance for arbitrary inputs of the same
// lengths. Passing ['--words', '10,8'] also binds the two word arguments
// in order. Omit --words for universal pricing where the checker permits it.
// Supply trusted source and compiler options, including --packed for byte
// input and output, or --byte-input for byte readers and word output.
export function loadCertified(bytes, source, lengths, options = []) {
  return runner(instantiate(prepare(bytes, { source, lengths, options })))
}

// Check a single reader at every length through upto in one checker call.
// Each binding creates an independent instance. Only the immutable module,
// the certified layout and the checker's numeric table are shared.
export function installCertified(bytes, source, upto, options = []) {
  if (!natural(upto) || upto > 65536) throw RangeError('expected a maximum length from 0 to 65536')
  if (typeof source !== 'string' || !source || !Array.isArray(options)) {
    throw TypeError('expected a source path and an array of compiler options')
  }
  const flags = Array.from(options)
  const reserved = ['--lengths', '--quote-json', '--quote-table', '--request-ops']
  for (const x of flags) {
    if (typeof x !== 'string') throw TypeError('expected string compiler options')
    if (reserved.includes(x)) throw Error(x + ' cannot be used with installCertified')
  }
  const {binary, quote: {base, rows, guest}} = prepare(bytes, {
    source, lengths: [upto], options: flags
  }, true)
  // Check the signature, layout and host imports at installation.
  // Drop the instance used for this check. No runner is retained here.
  const {image} = instantiate({binary, required: base.lengths, quote: base})
  function price(length) {
    if (!natural(length) || length > upto) throw RangeError('length outside the installed range')
    const [steps, cells, frames, calls, ops] = rows[length]
    return length === upto ? base : freezeQuote({
      ...base, lengths: [length], source: {steps, cells, frames, calls}, guest: {...base.guest, ops}
    })
  }
  function at(length) {
    const quote = price(length)
    return runner(instantiate({image, required: quote.lengths, quote}))
  }
  return Object.freeze(Object.assign(at, {guest, price}))
}

function guestLimits(limits) {
  if (!limits || ![null, Object.prototype].includes(Object.getPrototypeOf(limits))) {
    throw TypeError('expected an object of guest limits')
  }
  return Reflect.ownKeys(limits).map(name => {
    const value = limits[name]
    if (!guestFields.includes(name) || !Number.isSafeInteger(value) || value < 0) {
      throw Error('invalid guest limit: ' + String(name))
    }
    return [name, value]
  })
}

function candidate({ bytes, source, options = [] }, lengths, words) {
  if (typeof source !== 'string' || !source ||
      !(ArrayBuffer.isView(bytes) || bytes instanceof ArrayBuffer)) {
    throw TypeError('expected plugin bytes and a source path')
  }
  if (!Array.isArray(options)) throw TypeError('expected an array of compiler options')
  const flags = Array.from(options)
  if (flags.some(x => typeof x !== 'string')) throw TypeError('expected string compiler options')
  const explicit = requestedWords(flags)
  if (explicit && !sameVector(explicit, words)) throw Error('conflicting candidate --words')
  if (!explicit && words.length) flags.push('--words', words.join(','))
  const prepared = prepare(bytes, { source, lengths, options: flags })
  if (prepared.quote.wordCount !== words.length) {
    throw Error('candidate signature differs from the requested arguments')
  }
  return prepared
}

// The host supplies interchangeable programs and trusted checker options.
// Among candidates that fit, take the first with the lowest certified
// guest operation bound. Return null when none fit. Each run gets a fresh
// grant and the selected guest handles validation and quota, even at zero calls.
export function selectCertified(candidates, lengths, args, limits = {}) {
  if (!Array.isArray(candidates)) throw TypeError('expected an array of candidates')
  const sizes = Array.from(lengths, word)
  const grant = Array.from(args, word)
  if (!sizes.length || grant.length < 4) throw Error('expected reader lengths and four grants')
  const words = grant.slice(4)
  const caps = guestLimits(limits)
  let best = null, index, ports, lookup
  for (const [i, item] of Array.from(candidates).entries()) {
    const prepared = candidate(item, sizes, words)
    const { source, guest } = prepared.quote
    const names = prepared.quote.ports ?? defaultPorts
    if (ports && !sameVector(names, ports)) throw Error('candidate publication ports differ')
    if (ports && !sameLookup(lookup, prepared.quote.lookup)) throw Error('candidate lookups differ')
    ports = names
    lookup = prepared.quote.lookup
    if (!funded(source, grant) ||
        caps.some(([name, value]) => guest[name] > value)) continue
    if (!best || guest.ops < best.quote.guest.ops) {
      best = prepared
      index = i
    }
  }
  if (!best) return null
  const execute = runner(instantiate(best))
  return Object.freeze({
    index, quote: best.quote,
    run(input, publish) { return execute(input, grant, publish) }
  })
}

function parse(s) {
  if (!/^[0-9]+$/.test(s)) throw Error('expected an unsigned decimal word')
  return word(Number(s))
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  try {
    const [path, ...args] = process.argv.slice(2)
    const at = args.indexOf('--certify')
    const check = at < 0 ? null : args.splice(at + 1)
    if (check) {
      args.pop()
      if (!check.length) throw Error('expected --certify SOURCE [CAPS]')
    }
    const files = args[0] === '--bytes' || args[0] === '--u32le'
    const widths = files ? [args.shift() === '--bytes' ? 1 : 4] : []
    const inputs = [args.shift()]
    while (['--reader', '--reader-bytes', '--reader-u32le'].includes(args[0])) {
      const flag = args.shift()
      if ((flag !== '--reader') !== files) throw Error('cannot mix file and CSV readers')
      if (files) widths.push(flag === '--reader-bytes' ? 1 : 4)
      inputs.push(args.shift())
    }
    if (!path || inputs.some(x => !x) || args.length < 4) {
      throw Error('usage: node tools/plugin.mjs MODULE (CSV [--reader CSV]... | (--bytes|--u32le) PATH [(--reader-bytes|--reader-u32le) PATH]...) STEPS CELLS FRAMES CALLS [WORD ...] [--refuse | [--decline CSV] [--write PATH | --write-u32le PATH]] [--certify SOURCE [--packed | --byte-input] [--words CSV] [CAPS]]')
    }
    const sources = files ? inputs.map((path, i) => ({ path, width: widths[i] }))
      : inputs.map(s => s === '-' ? [] : s.split(',').map(parse))
    const { invoke, ports, lookup } = instantiate(prepare(readFileSync(path), check && {
      source: check[0], lengths: sources.map(s => files ? fileLength(s) : s.length), options: check.slice(1)
    }))
    if (lookup) throw Error('lookup requires explicit callbacks through load or loadCertified')
    const named = !sameVector(ports, defaultPorts)
    const decline = args.indexOf('--decline')
    let refused = []
    if (decline >= 0) {
      refused = args.splice(decline, 2)[1]?.split(',')
      if (!validPorts(refused) || refused.some(name => !ports.includes(name))) {
        throw Error('--decline requires distinct publication port names')
      }
    }
    let send = () => true
    if (args.at(-1) === '--refuse' && decline < 0) {
      args.pop()
      refused = ports
    } else if (args.at(-2) === '--write' || args.at(-2) === '--write-u32le') {
      const [flag, destination] = args.splice(-2)
      const width = flag === '--write' ? 1 : 4
      send = payload => writePayload(destination, width, payload, named)
    }
    const handler = name => refused.includes(name) ? () => false : send
    const publish = named ? Object.fromEntries(ports.map(name => [name, handler(name)])) : handler('publish')
    console.log(JSON.stringify(invoke(sources, args.map(parse), publish, files)))
  } catch (error) {
    console.error(error.message)
    process.exitCode = 2
  }
}
