// Rebuild without the proof system. A hash names an image for repeatability.
// Each image still requires its own proof against the literal module bytes.
import assert from 'node:assert/strict'
import {createHash} from 'node:crypto'
import {mkdirSync, readFileSync, writeFileSync} from 'node:fs'
import {join} from 'node:path'
import {fileURLToPath} from 'node:url'
import {buildC} from '../../review/suppliers/c.mjs'
import {build} from '../../review/ceilings/holdout/build.mjs'
import {replay} from '../../review/ceilings/holdout/test.mjs'
import {testPolicy} from '../../review/ceilings/policy.mjs'

const here = fileURLToPath(new URL('.', import.meta.url))
const study = join(here, '../../review/ceilings')
const records = readFileSync(join(study,'primary.jsonl'),'utf8').trim().split('\n').map(JSON.parse)
const out = process.argv[2]
assert(out && process.argv.length === 3,'expected a new directory')
mkdirSync(out)
const hints = JSON.parse(readFileSync(join(here,'hints.json')))
for (const row of records) {
  const {id,n,sha256} = row
  const payment = /^\d+$/.test(id), task = id.split('-')[0]
  const path = join(payment ? join(study,'../suppliers') : study, 'attempts',id,'supplier.c')
  const bytes = payment ? buildC(path) : await build(task,path)
  assert.equal(createHash('sha256').update(bytes).digest('hex'),sha256,'rebuild differs for '+id)
  const limit = hints[sha256].budget
  const table = Array(n + 1).fill(limit)
  const observed = payment ? testPolicy(bytes,table) : replay(task,bytes,table)
  for (const key of ['largest','samples','denials'])
    assert.equal(observed[key],row.replay[key])
  if (payment) {
    assert(limit < row.paired.ceiling)
    for (const [key,[ticks]] of Object.entries(observed.usage))
      assert.equal(ticks,row.replay.usage[key][0])
  }
  writeFileSync(join(out, id+'.wasm'),bytes,{flag:'wx'})
  console.log(id,observed.largest,'observed of',limit,'proposed')
}
