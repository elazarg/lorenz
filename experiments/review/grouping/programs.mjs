// Generate the same controls for two reductions. Keep the real lookup
// consumer unchanged and use the actual row example as the first control.
import {readFileSync} from 'node:fs'
const example = name => readFileSync(new URL('../../../examples/plugins/' + name, import.meta.url), 'utf8')
const rows = example('allowance-rows.lorlib')
const report = rows.slice(rows.indexOf('stream reportAllowance'))
export const variants = ['rows', 'last', 'two', 'marks', 'slots', 'suffix', 'hybrid', 'counted', 'namedSlots', 'named', 'table', 'boundedTable']

// Index positions, never key bits. Tree leaves are eight scalar masks,
// sufficient for every request admitted at the client's 512-word cap.
function tree(store, lo = 0, hi = 8) {
  if (lo + 1 === hi) return store ? `set m${lo} = m${lo} | bit;` : `m${lo}`
  const mid = (lo + hi) / 2
  const l = tree(store, lo, mid), r = tree(store, mid, hi)
  return store ? `if j < ${32*mid} { ${l} } else { ${r} }`
               : `select(i < ${32*mid}, ${l}, ${r})`
}

const keys = 'let a = 0; let b = 0;'
// The first two distinct keys have fixed output positions. They can be
// reduced in place. a == b means we have seen only one distinct key.
function slots(pay, k, x, named=false) {
  const field = (i,key) => named ? `dst[${Math.floor(i/3)}].${key}` : `dst[${i}]`
  const add = i => pay ? `update ${field(i,'total')} as old = old + ${x} into hit;`
    : `update ${field(i,'count')} as old = old + 1 into hit;
      update ${field(i+1,'peak')} as old = max(old, ${x}) into hit;`
  const start = !named ? `emit dst ${k}; emit dst ${pay ? x : '1'}; emit dst ${pay ? '0' : x};`
    : pay ? `emit dst {payee = ${k}, total = ${x}, limit = 0};`
          : `emit dst {device = ${k}, count = 1, peak = ${x}};`
  return `if i == 0 {
      set a = ${k}; set b = a; ${start}
    } else if ${k} == a { let hit = 0; ${add(1)} }
    else if b == a { set b = ${k}; ${start} }
    else if ${k} == b { let hit = 0; ${add(4)} }
    else`
}

const masks = Array.from({length:8},(_,i) => `let m${i} = 0;`).join(' ')

// Scan the suffix once per group. In the counted version the row
// schedule supplies the budget and the first missing ID stops the loop.
function later(pay, id, x, emit, counted, named) {
  const index = field => named ? `pos >> 1 in batch.${field}`
    : field === 'amount' || field === 'value' ? 'pos + 1 in batch' : 'pos in batch'
  return `if ((${tree(false)} >> (i & 31)) & 1) == 0 {
    let total = ${pay ? x + ';' : '1; let peak = ' + x + ';'}
    let pos = (i + 1) << 1;
    repeat ${counted ? 'len(batch) / 2' : 'min((len(batch) - pos) >> 1, 256)'} {
      if index other = ${index(pay ? 'payee' : 'device')} {
        if other == ${id} {
          if index y = ${index(pay ? 'amount' : 'value')} {
            let j = pos >> 1;
            let bit = 1 << (j & 31);
            ${tree(true)}
            ${pay ? 'set total = total + y;' : 'set total = total + 1; set peak = max(peak,y);'}
          }
        }
      } ${counted ? 'else { break; }' : ''}
      set pos = pos + 2;
    }
    ${emit}
  }`
}

function suffix(pay, hybrid, counted) {
  const emit = hybrid ? `emit dst key; emit dst total; emit dst ${pay ? '0' : 'peak'};` :
    'emit dst ' + (pay ? '{payee = key, total = total, limit = 0};' : '{device = key, count = total, peak = peak};')
  return `${masks} ${hybrid ? keys : ''}
  let i = 0;
  let aligned = ((len(batch) & 1) == 0) & (len(batch) <= 512);
  repeat ${counted ? 'len(batch) / 2' : 'min(select(aligned, len(batch) >> 1, 0), 256)'} {
    ${counted ? 'if !aligned { break; }' : ''}
    if index key = i << 1 in batch {
      if index x = (i << 1) + 1 in batch {
        ${pay ? `if (x == 0) | (x > left) { set left = 1; break; }
        set left = left - x;` : ''}
        ${hybrid ? slots(pay,'key','x') : ''}
        ${later(pay,'key','x',emit,counted,false)}
      }
    }
    set i = i + 1;
  }
  if !aligned { set ${pay ? 'left = 1' : 'valid = 0'}; }`
}

// Search only the rows already emitted, then update a match or append
// the next distinct key. The bounded variant first checks its 256-row cap.
function table(pay, bounded) {
  const j = bounded ? 'row & 255' : 'row'
  const key = pay ? 'payee' : 'device'
  return `let row = 0;
  let found = 0;
  repeat len(batch) / 2 {
    if index prior = ${j} in dst.${key} {
      if prior == p.${key} { set found = 1; break; }
    } else { break; }
    set row = row + 1;
  }
  if found {
    ${pay ? `update dst[${j}].total as old = old + p.amount into found;`
           : `update dst[${j}].count as old = old + 1 into found;
              update dst[${j}].peak as old = max(old,p.value) into found;`}
  } else {
    ${pay ? 'emit dst {payee = p.payee, total = p.amount, limit = 0};'
           : 'emit dst {device = p.device, count = 1, peak = p.value};'}
  }`
}

export function program(pay, kind) {
  const counted = kind === 'counted'
  const marks = kind === 'marks', hybrid = kind === 'hybrid' || counted
  const raw = kind === 'suffix' || hybrid, flat = kind === 'slots' || hybrid
  const client = pay ? example(flat ? 'allowance.lor' : 'allowance-rows.lor') :
    'use "devices.lorlib";\nplugin summarize upto 512 publish with quota(Calls);\n'
  if (pay && kind === 'rows') return {client, provider:rows}
  const fields = pay ? '{payee,total,limit}' : '{device,count,peak}'
  const key = pay ? 'payee' : 'device'
  const emit = pay ? 'emit dst {payee = p.payee, total = total, limit = 0};'
    : 'emit dst {device = p.device, count = total, peak = peak};'
  const scan = `${marks ? '' : 'let first = 1;'}
    let total = 0; ${pay ? '' : 'let peak = 0;'}
    for q at j in batch {
      if q.${key} == p.${key} {
        ${marks ? `let bit = 1 << (j & 31); ${tree(true)}` : 'if j < i { set first = 0; break; }'}
        ${pay ? 'set total = total + q.amount;' : 'set total = total + 1; set peak = max(peak, q.value);'}
      }
    }
    ${marks ? emit : 'if first { ' + (flat ? `emit dst p.${key}; emit dst total; emit dst ${pay ? '0' : 'peak'};` : emit) + ' }'}`
  const id = 'p.' + key, x = pay ? 'p.amount' : 'p.value'
  const [init, body] = {
    rows: ['', scan],
    table: ['', table(pay,false)],
    boundedTable: ['', table(pay,true)],
    last: ['let a = 0;', `if (i == 0) | (p.${key} != a) {
      set a = p.${key}; ${scan}
    }`],
    two: [keys, `if (i == 0) | ((p.${key} != a) & (p.${key} != b)) {
      set b = select(i == 0, p.${key}, a);
      set a = p.${key}; ${scan}
    }`],
    suffix: ['', ''], hybrid: ['', ''],
    marks: [masks,
      `if ((${tree(false)} >> (i & 31)) & 1) == 0 { ${scan} }`],
    counted: ['', ''],
    slots: [keys, `${slots(pay,id,x)} { ${scan} }`],
    namedSlots: [keys, `${slots(pay,id,x,true)} { ${scan} }`],
    named: [masks + ' ' + keys, `${slots(pay,id,x,true)} ${later(pay,id,x,emit,true,true)}`]
  }[kind]
  // A nonzero remainder followed by break rejects without a separate valid
  // flag. Validate every payment, even when the aggregate was precomputed.
  const provider = `export ${pay ? 'groupPayments, reportAllowance' : 'summarize'};

stream ${pay ? 'groupPayments' : 'summarize'}(mut array dst ${flat ? '' : fields},
       array batch ${raw ? '' : pay ? '{payee,amount}' : '{device,value}'}${pay ? ', word control' : ''}) returns word steps infer {
  ${pay ? 'let left = control;' : ''}
  ${pay ? '' : 'let valid = 1;'}
  ${raw ? suffix(pay,hybrid,counted) : `${init}
  for p at i in batch {
    ${marks || kind === 'named' || kind === 'boundedTable' ? `if len(batch) > 512 { set ${pay ? 'left = 1' : 'valid = 0'}; break; }` : ''}
    ${pay ? `if (p.amount == 0) | (p.amount > left) { set left = 1; break; }
    set left = left - p.amount;` : ''}
    ${body}
  }`}
  return ${pay ? 'left == 0' : 'valid'};
}
${pay ? report : ''}`
  let depth = 0
  const formatted = provider.split('\n').map(s => s.trim()).filter(Boolean).map(line => {
    const indent = depth - Number(line.startsWith('}'))
    depth += line.split('{').length - line.split('}').length
    return '  '.repeat(indent) + line.replace(/ ,/g,',')
  }).join('\n')
  return {client, provider:formatted + '\n'}
}
