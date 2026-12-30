// Generate the same controls for two reductions. Keep the real lookup
// consumer unchanged and use the actual row example as the first control.
import {readFileSync} from 'node:fs'
const example = name => readFileSync(new URL('../../../examples/plugins/' + name, import.meta.url), 'utf8')
const rows = example('allowance-rows.lorlib')
const report = rows.slice(rows.indexOf('stream reportAllowance'))
export const variants = ['rows', 'last', 'two', 'marks', 'slots', 'suffix', 'hybrid']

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
function slots(pay, k, x) {
  const add = i => pay ? `update dst[${i}] as old = old + ${x} into hit;`
    : `update dst[${i}] as old = old + 1 into hit;
      update dst[${i+1}] as old = max(old, ${x}) into hit;`
  const start = `emit dst ${k}; emit dst ${pay ? x : '1'}; emit dst ${pay ? '0' : x};`
  return `if i == 0 {
      set a = ${k}; set b = a; ${start}
    } else if ${k} == a { let hit = 0; ${add(1)} }
    else if b == a { set b = ${k}; ${start} }
    else if ${k} == b { let hit = 0; ${add(4)} }
    else`
}

const masks = Array.from({length:8},(_,i) => `let m${i} = 0;`).join(' ')

// Read only IDs in the ungrouped suffix. Fetch the second word and set
// its position bit on a match. The input here is a raw array.
function suffix(pay, hybrid) {
  return `${masks} ${hybrid ? keys : ''}
  let i = 0;
  let aligned = ((len(batch) & 1) == 0) & (len(batch) <= 512);
    repeat min(select(aligned, len(batch) >> 1, 0), 256) {
      if index key = i << 1 in batch {
        if index x = (i << 1) + 1 in batch {
          ${pay ? `if (x == 0) | (x > left) { set left = 1; break; }
          set left = left - x;` : ''}
          ${hybrid ? slots(pay,'key','x') : ''}
          if ((${tree(false)} >> (i & 31)) & 1) == 0 {
            let total = ${pay ? 'x;' : '1; let peak = x;'}
            let pos = (i + 1) << 1;
            repeat min((len(batch) - pos) >> 1, 256) {
              if index other = pos in batch {
                if other == key {
                  if index y = pos + 1 in batch {
                    let j = pos >> 1;
                    let bit = 1 << (j & 31);
                    ${tree(true)}
                    ${pay ? 'set total = total + y;' : 'set total = total + 1; set peak = max(peak,y);'}
                  }
                }
              }
              set pos = pos + 2;
            }
            ${hybrid ? `emit dst key; emit dst total; emit dst ${pay ? '0' : 'peak'};` :
              'emit dst ' + (pay ? '{payee = key, total = total, limit = 0};' : '{device = key, count = total, peak = peak};')}
          }
        }
      }
      set i = i + 1;
    }
  if !aligned { set ${pay ? 'left = 1' : 'valid = 0'}; }`
}

export function program(pay, kind) {
  const marks = kind === 'marks', hybrid = kind === 'hybrid'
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
  const [init, body] = {
    rows: ['', scan],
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
    slots: [keys, `${slots(pay,'p.' + key,pay ? 'p.amount' : 'p.value')} { ${scan} }`]
  }[kind]
  // A nonzero remainder followed by break rejects without a separate valid
  // flag. Validate every payment, even when the aggregate was precomputed.
  const provider = `export ${pay ? 'groupPayments, reportAllowance' : 'summarize'};

stream ${pay ? 'groupPayments' : 'summarize'}(mut array dst ${flat ? '' : fields},
       array batch ${raw ? '' : pay ? '{payee,amount}' : '{device,value}'}${pay ? ', word control' : ''}) returns word steps infer {
  ${pay ? 'let left = control;' : ''}
  ${pay ? '' : 'let valid = 1;'}
  ${raw ? suffix(pay,hybrid) : `${init}
  for p at i in batch {
    ${marks ? `if len(batch) > 512 { set ${pay ? 'left = 1' : 'valid = 0'}; break; }` : ''}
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
