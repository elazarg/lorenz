// Run both the successful calibration and deliberate departures from
// the contract. None of these cases counts as a trial submission.
import assert from 'node:assert/strict'
import {mkdtempSync, readFileSync, rmSync, writeFileSync} from 'node:fs'
import {tmpdir} from 'node:os'
import {join} from 'node:path'
import {fileURLToPath} from 'node:url'
import {score} from './score.mjs'

const file = path => fileURLToPath(new URL(path,import.meta.url))
const l = file('../batch/supplier.lorlib'), c = file('control.c')
const read = path => readFileSync(path,'utf8')
const base = score(l,c)
for (const v of [base.self, base.installed, base.c]) {
  assert.equal(v.samples,969)
  assert.equal(v.denials,1541)
}
assert.deepEqual(base.offers,[true,true])
assert.equal(base.standalone.over.steps,513)
assert.equal(base.fit,true)
assert.equal(base.installedCosts.first,null)
console.log('calibration',JSON.stringify(base))

function change(path, original, from, to) {
  const src = read(original)
  assert(src.includes(from))
  writeFileSync(path,src.replace(from,to))
}

const controls = [
  ['zero', ['request.limit - request.total','0'],
    ['rows[i].limit -= rows[i].total;', 'rows[i].limit = 0;']],
  ['refuse', ['return permitted;', 'return 0;'],
    ['return 1;', 'return 0;']],
  ['extra', ['if seen == 0','if 1'],
    ['j < count && out[j].payee != payee','j < count']],
  ['order', ['pos < index','pos > index'],
    ['return control ? INVALID_COUNT : count;',`
    for (u32 i = 0; i < count/2; ++i) {
        const Row tmp = out[i];
        out[i] = out[count-1-i];
        out[count-1-i] = tmp;
    }
    return control ? INVALID_COUNT : count;`]],
  ['stale', ['request.limit - request.total','prior - request.total'],
    ['rows[i].limit -= rows[i].total;',`
        u32 current = rows[i].limit;
        rows[i].limit = prior - rows[i].total;
        prior = current;`]]
]

const dir = mkdtempSync(join(tmpdir(),'controls-'))
try {
  const library = join(dir,'supplier.lorlib'), impl = join(dir,'supplier.c')
  for (const [name,policy,table] of controls) {
    change(library,l,...policy)
    change(impl,c,...table)
    if (name === 'stale') {
      change(impl,impl,'for (u32 i = 0; i < n; ++i) {\n        if (rows',
        'u32 prior = 0;\n    for (u32 i = 0; i < n; ++i) {\n        if (rows')
      change(library,library,'let permitted = 1;','let prior = 0; let permitted = 1;')
      change(library,library,'prior - request.total};','prior - request.total}; set prior = request.limit;')
    }
    const out = score(library,impl,{diagnose:false})
    assert.match(out.self.failure,/^sample /)
    assert.match(out.c.failure,/^sample /)
    assert.equal(out.installedCosts,undefined)
    assert.match(out.installed.failure,/cannot prove matching|pass price unproved/)
    console.log(name,out.self.failure,out.c.failure,out.installed.failure)
  }
  // Independent resource controls. One extra source step at zero
  // payments versus an actual guest operation overrun on empty input.
  change(library,l,'let ok = 1;','let ok = !0;')
  change(impl,c,'u32 count = 0;',`u32 count = 0;
    if (n == 0) {
        volatile u32 work = 0;
        for (u32 i = 0; i < 128; ++i) ++work;
    }`)
  const out = score(library,impl,{diagnose:false})
  assert.equal(out.self.samples,969)
  assert.equal(out.installedCosts,undefined)
  assert.equal(out.installed.failure,'pass price unproved')
  assert.match(out.c.failure,/^sample \d+ n=0 cutoff after 0 queries and 0 publications$/)
  console.log('over budget',out.installed.failure,out.c.failure)
} finally { rmSync(dir,{recursive:true,force:true}) }
